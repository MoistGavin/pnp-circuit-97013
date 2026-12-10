/* Formula sizes on Boolean monotone care rows. Both submasks are always smaller. */
void fill_formula_costs(const unsigned *p_leaves, const unsigned *q_leaves,
                        unsigned p_max, unsigned q_max, unsigned char *cost)
{
    const unsigned cells = q_max + 1;
    for (unsigned p = 0; p <= p_max; ++p) {
        const unsigned anchor_p = p & -p;
        for (unsigned q = 0; q <= q_max; ++q) {
            unsigned best = 254;
            if (p == 0 || q == 0 || (p_leaves[p] & q_leaves[q]) != 0) {
                cost[p * cells + q] = 0;
                continue;
            }
            for (unsigned part = (p - 1) & p; part > 0; part = (part - 1) & p) {
                if (part & anchor_p) {
                    const unsigned v = cost[part * cells + q] + cost[(p ^ part) * cells + q] + 1U;
                    if (v < best) {
                        best = v;
                        if (best == 1) break;
                    }
                }
            }
            const unsigned anchor_q = q & -q;
            if (best > 1) {
                for (unsigned part = (q - 1) & q; part > 0; part = (part - 1) & q) {
                    if (part & anchor_q) {
                        const unsigned v = cost[p * cells + part] + cost[p * cells + (q ^ part)] + 1U;
                        if (v < best) {
                            best = v;
                            if (best == 1) break;
                        }
                    }
                }
            }
            cost[p * cells + q] = (unsigned char) best;
        }
    }
}
