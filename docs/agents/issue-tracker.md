# Issue tracker: GitHub

Issues and specs for this checkout live in `kebathoai/Modified_SAT_Attack_on_Logic_Locking` GitHub Issues. This is the writable fork of `descyphy/Modified_SAT_Attack_on_Logic_Locking`. Use `--repo kebathoai/Modified_SAT_Attack_on_Logic_Locking` with the `gh` CLI so operations do not target the upstream repo.

## Conventions

- Create: `gh issue create --repo kebathoai/Modified_SAT_Attack_on_Logic_Locking --title "..." --body-file <file>`
- Read: `gh issue view <number> --repo kebathoai/Modified_SAT_Attack_on_Logic_Locking --json number,title,body,labels,comments`
- List: `gh issue list --repo kebathoai/Modified_SAT_Attack_on_Logic_Locking` with appropriate state and label filters.
- Apply or remove labels: `gh issue edit <number> --repo kebathoai/Modified_SAT_Attack_on_Logic_Locking --add-label "..."` / `--remove-label "..."`
- Close: explain in a comment, then close the issue.

Before issue operations, verify the target with `gh repo view kebathoai/Modified_SAT_Attack_on_Logic_Locking --json nameWithOwner`.

## Pull requests as a triage surface

No. Pull requests are not treated as incoming requests.

When a skill says “publish to the issue tracker”, create a GitHub issue.
