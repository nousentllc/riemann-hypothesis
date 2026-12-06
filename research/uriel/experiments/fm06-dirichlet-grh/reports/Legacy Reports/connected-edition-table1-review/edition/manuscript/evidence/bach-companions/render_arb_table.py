"""Render the two certified parity margins from the exact integer numerators."""
import json
import sys
from decimal import Decimal, ROUND_FLOOR
from pathlib import Path


def short(value):
    return format(Decimal(value).quantize(Decimal('.001')), 'f')


def table(data):
    lines = [r'\begin{table}[htbp]\centering\small',
             r'\begin{tabular}{rrrrrrr}\toprule',
             r'Row & $L_0$ & $L_1$ & $a$ & $k$ & even lower bound & odd lower bound\\\midrule']
    for i, row in enumerate(data['intervals'], 1):
        margins = [Decimal(n) / data['denominator'] for n in row['paired_margin_lower_numerators']]
        display = [format(v.quantize(Decimal('.0001'), rounding=ROUND_FLOOR), 'f') for v in margins]
        lines.append(' & '.join([str(i), short(row['L_lo']), short(row['L_hi']), short(row['a']),
                                 str(row['k']), *display]) + r'\\')
    lines.extend([r'\bottomrule\end{tabular}',
                  r'\caption{Rigorous lower bounds for both parities in Lemma~\ref{lem:cert}. Each margin is rounded down to four decimal places. Endpoints in $L=\log m$ and smoothing parameters are displayed to three decimals for orientation. The verifier uses the full written decimals recorded in \texttt{arb-paired.json}.}\label{tab:cert}',
                  r'\end{table}'])
    return '\n'.join(lines)+'\n'


if __name__ == '__main__':
    print(table(json.loads(Path(sys.argv[1]).read_text())),end='')
