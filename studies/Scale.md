# What does a fixed scaling factor predict?

[In the interview at 1:07:01](https://www.youtube.com/watch?v=N-bRM1kYuNA&t=4021s), Jaimungal asks for a numerical range for a positive cosmological constant. Langan says he has made calculations and wants to publish them first. [At 3:45:45](https://www.youtube.com/watch?v=N-bRM1kYuNA&t=13545s) he claims explanatory exclusivity for dark energy.

## Give the proposal its strongest simple reading

The [2002 paper, p. 30](https://www.infolab.ho.ua/Langan_CTMU_092902%281%29.pdf#page=30) invokes a time-independent rescaling per event. [Physics and Metaphysics, Appendix B](https://chrislangan.ai/wp-content/uploads/2026/07/the-portable-chris-langan.pdf) discusses reciprocal scaling, clock rescaling, light propagation and redshift. It aims to preserve valid relationships of expanding-space cosmology while changing their interpretation. The essay discusses observed supernova results. The collected text carries a 1998–2002 copyright range. We did not verify the text or date of an earlier original issue.

If a ruler shrinks by the same fraction at each step, the size of a fixed span in ruler units grows by a multiplier r > 1. For three successive apparent sizes D, Dr and Dr², the successive increases are D(r−1) and Dr(r−1). The second increase is larger. Over positive elapsed intervals a and b, the second average speed exceeds the first exactly when **b/a < r**. Equal intervals suffice.

[Scale.lean](Scale.lean) checks the algebra for positive rational multipliers r = (h+k)/h after clearing denominators. Sizes are d·h², d·h(h+k) and d·(h+k)². Durations are positive integer counts in a chosen time unit. This covers rational ratios after choosing units. The cross-product lemma holds more generally as arithmetic, but speed comparisons require positive intervals.

| Apparent sizes | Time intervals | Average speeds | Finding |
| --- | --- | --- | --- |
| 1, 2, 4 | 1, 1 | 1, 2 | Rising |
| 1, 2, 4 | 1, 2 | 1, 1 | Constant |
| 1, 2, 4 | 1, 3 | 1, 2/3 | Falling |

These are sensitivity tests of the ratio rule. The latter two clocks have not been shown to satisfy Langan’s full account of how clocks rescale. If a tick is defined to be one event, the equal-interval theorem applies in that time variable. Turning this into an observation requires an independent relation between those event counts, elapsed time on measured clocks and a light signal. The calculation here is a difference of two average speeds. It supplies neither an instantaneous derivative nor a value of Λ.

## Historical and empirical comparison

[Riess et al.](https://arxiv.org/abs/astro-ph/9805201) reported evidence on 15 May 1998 in the public preprint record. [Perlmutter et al.](https://arxiv.org/abs/astro-ph/9812133) submitted another supernova analysis on 8 December 1998. They favored positive Λ in the cosmological models examined. Thus the 2002 account alone cannot document an advance prediction. We found no pre-observation dated quantitative derivation in the reviewed material. This leaves open the existence of other work.

For a discriminating test, derive a distance-versus-redshift curve, specify allowed adjustable parameters, identify a difference from the comparison cosmology, and fix how observational error will be handled before inspecting held-out data. Equivalent predictions cannot decide between the two interpretations on that observable. We did not fit observations or independently measure dark energy.
