"""Summarise only completed fixed-length proofs and separately list every open colour."""
from collections import Counter
from geometry import HERE, pieces, read, save


def coverage():
    geometry = read(HERE/'geometry-91.json')
    ledger = read(HERE/'decisions-91.json')
    masks = {}
    expected = set()
    totals = Counter()
    for ident, row in geometry['masks'].items():
        returned, = [p for p in pieces(set(row['other'])) if len(p) >= 3]
        statuses = []
        for colour in (0, 1):
            key = f'{ident}-{returned[0]}-{returned[-1]}-{colour}'
            expected.add(key)
            decision = ledger.get(key, {})
            status = decision.get('status', 'unattempted')
            if status == 'excluded':
                assert (HERE/'proofs'/decision['proof']).is_file()
                assert decision['replay']
            statuses.append(status)
            totals[status] += 1
        masks[ident] = statuses
    assert set(ledger) <= expected
    closed = {h for h,ss in masks.items() if set(ss) <= {'excluded', 'parity'}}
    windows = {w:[h for h in r['masks'] if h not in closed] for w,r in geometry['windows'].items()}
    return dict(target_edges=192, masks=len(masks), completed_masks=len(closed),
                closed_windows=[w for w,remaining in windows.items() if not remaining],
                unresolved_masks_per_window=windows, endpoint_colour_decisions=totals, mask_status=masks)


if __name__ == '__main__':
    result = coverage()
    save(HERE/'coverage-192.json',result)
    print(result['endpoint_colour_decisions'], 'closed windows', result['closed_windows'])
