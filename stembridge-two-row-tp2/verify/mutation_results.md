# Mutation results (mutate_certs.py)

Expected: controls ACCEPTED by both checkers; every mutant REJECTED by both (timeouts and crashes count as failures); python -O REFUSED.

| shape | mutation | C checker | Python checker |
|---|---|---|---|
| (3,2) | control: unmodified | ACCEPTED | ACCEPTED |
| (3,2) | mass + 1 | REJECTED | REJECTED |
| (3,2) | mass - 1 | REJECTED | REJECTED |
| (3,2) | drop a triple | REJECTED | REJECTED |
| (3,2) | swap positive/negative | REJECTED | REJECTED |
| (3,2) | change split variable | REJECTED | REJECTED |
| (3,2) | truncate last line | REJECTED | REJECTED |
| (3,2) | trailing node | REJECTED | REJECTED |
| (3,2) | cancellation leaf -> N | REJECTED | REJECTED |
| (3,2) | false root: -(n+1) on n-cycles | REJECTED | REJECTED |
| (3,2) | python -O (asserts off) | - | REFUSED |
| (5,2) | control: unmodified | ACCEPTED | ACCEPTED |
| (5,2) | mass + 1 | REJECTED | REJECTED |
| (5,2) | mass - 1 | REJECTED | REJECTED |
| (5,2) | drop a triple | REJECTED | REJECTED |
| (5,2) | swap positive/negative | REJECTED | REJECTED |
| (5,2) | change split variable | REJECTED | REJECTED |
| (5,2) | truncate last line | REJECTED | REJECTED |
| (5,2) | trailing node | REJECTED | REJECTED |
| (5,2) | cancellation leaf -> N | REJECTED | REJECTED |
| (5,2) | false root: -(n+1) on n-cycles | REJECTED | REJECTED |
| (5,2) | python -O (asserts off) | - | REFUSED |

Overall: PASS
