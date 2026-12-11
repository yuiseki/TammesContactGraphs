# Repository Workflow & Branch Governance (`TammesContactGraphs`)

## Branch and PR Rules

1. Always start every mission from the latest `origin/main` (`git fetch --all --prune`).
2. Use one dedicated working branch per mission.
3. Integrate every completed mission into `main` via a Pull Request (merge commit recommended; never push directly to `main`, force push, or self-merge).
4. Delete merged working branches promptly (both locally with `git branch -d` and remotely) only after confirming the branch HEAD is an ancestor of `origin/main` (`git merge-base --is-ancestor`).
5. Never branch the next mission off an unmerged working branch.
6. If network constraints prevent pushing, preserve local commits on the mission branch and explicitly report the branch as pending integration along with exact host-side push/PR commands.
7. Treat `main` as the single canonical source of integrated research artifacts.

## Safety Prohibitions

- Never use `git branch -D`, `git reset --hard`, `git clean -fd`, or `git push --force` for branch cleanup.
- Never modify Lean proofs, M3–M6 trusted statements, or recorded empirical results without running full regression and CI verification (`scripts/verify_lean_ci.sh` and `tests/`).
