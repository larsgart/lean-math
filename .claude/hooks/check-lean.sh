#!/usr/bin/env bash
# PostToolUse: after Claude edits a .lean file here, build it and feed the result back.
export PATH="$HOME/.elan/bin:$PATH"
file=$(jq -r '.tool_input.file_path // empty')
cd "$CLAUDE_PROJECT_DIR" || exit 0
rel=$(realpath --relative-to=. "$file" 2>/dev/null)
[[ $rel == LeanMath/*.lean && -f $rel ]] || exit 0
mod=${rel%.lean}; mod=${mod//\//.}

out=$(timeout 150 lake build "$mod" 2>&1); code=$?
out=$(grep -vE '^trace:|^. \[|^Build completed|^Some required|^- |^error: build failed' <<<"$out" | head -c 8000)
if ((code == 124)); then echo "lake build $mod timed out after 150s" >&2; exit 2; fi
if ((code)); then printf 'lake build %s failed:\n%s\n' "$mod" "$out" >&2; exit 2; fi
if [[ -n $out ]]; then msg="$mod builds, with messages:"$'\n'"$out"; else msg="$mod builds cleanly. Run ./verify $rel before calling it proved."; fi
jq -n --arg m "$msg" '{hookSpecificOutput: {hookEventName: "PostToolUse", additionalContext: $m}}'
