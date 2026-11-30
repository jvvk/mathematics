"""Independent labelled-edge minimax: no ternary quotient, n <= 6."""
from functools import cache

for n in range(1, 7):
    edges = 3 * n + 1
    full = (1 << edges) - 1
    boxes = [
        (1 << b) | (1 << (b + 1))
        | (1 << (n + 1 + 2 * b)) | (1 << (n + 2 + 2 * b))
        for b in range(n)
    ]
    adjacent = [[box for box in boxes if box & (1 << e)] for e in range(edges)]

    @cache
    def value(mask, player):
        if mask == full:
            return 0
        result = n + 1 if player == 0 else -1
        for edge in range(edges):
            bit = 1 << edge
            if mask & bit:
                continue
            after = mask | bit
            completed = sum((after & box) == box for box in adjacent[edge])
            candidate = (completed if player == 0 else 0) + value(
                after, player if completed else 1 - player
            )
            result = min(result, candidate) if player == 0 else max(result, candidate)
        return result

    score = value(0, 0)
    print(f"RAW n={n} value={score} states={value.cache_info().currsize}", flush=True)
    value.cache_clear()
