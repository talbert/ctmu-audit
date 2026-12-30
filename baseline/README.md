# Testing the CTMU one inference at a time

Start with one question. Does the assertion that reality is closed imply that reality has an explanation? This pilot compares the short argument in the interview with the stronger requirements in Langan’s papers. A separate example uses Gödel’s ontological argument to show how a small change to a definition can alter a result.

## What the pilot settles

In the [interview at 25:39](https://www.youtube.com/watch?v=N-bRM1kYuNA&t=1539s), anything affecting reality counts as internal to it. [At 1:03:35](https://www.youtube.com/watch?v=N-bRM1kYuNA&t=3815s), Langan connects closure to self-explanation. The 2002 paper adds the Metaphysical Autology Principle (MAP). I split its requirements into two claims to see what each contributes.

| Claim in this reconstruction | What it contributes |
| --- | --- |
| Causal closure | Anything affecting reality belongs to reality. |
| Closure under explanatory reference | Any ground that answers the question belongs to reality. |
| No explanatory gaps | Every meaningful question about essential structure has an answer. The pilot places “Why does reality exist?” in this class. |

**Result.** The second and third claims together entail an internal explanation. The first claim is redundant for this derivation. With the second claim fixed, requiring an internal answer to each question in scope is logically equivalent to requiring an answer. The issue therefore shifts to Langan’s justification for the third claim.

[Closure.lean](Closure.lean) proves this for arbitrary types of grounds and questions. [check_map.py](check_map.py) independently checks all eight ways to include or omit the three assumptions, using three candidates and one question. All eight sets of assumptions have models. A counterexample suffices to refute an implication under the stated interpretation. A successful finite search alone cannot justify an unrestricted theorem.

| Premises imposed | Example permitted |
| --- | --- |
| Causal and reference closure | Internal activity occurs, yet nothing explains why reality exists. |
| Causal closure and no gaps | A hypothetical external ground explains without acting causally. Reference closure excludes this case. |
| All three | An internal subsystem supplies an answer. A separate model lets the whole supply it. |

The last distinction matters only if one interprets self-explanation as requiring the whole itself to be the ground. Langan’s language about a network may support the weaker reading. We represent a ground as a possible basis for an explanation, including a network, and treat adequacy as primitive. These checks do not establish a noncircular explanation, a conscious universe, or a deity.

## Sources used in the next pass

| Source and locator | Question to investigate |
| --- | --- |
| [The Cognitive-Theoretic Model of the Universe (2002)](https://megafoundation.substack.com/p/the-cognitive-theoretic-model-of), pp. 20–21 | Why would stable distinctions require explanatory completeness? What licenses the inference from a meaningful question to an answer? |
| [An Introduction to Mathematical Metaphysics (2017)](https://cosmosandhistory.org/index.php/journal/article/view/618), p. 321 | Is self-explanation a definitional part of total self-containment or a consequence? |
| [The Metaformal System (2018)](https://cosmosandhistory.org/index.php/journal/article/view/740), p. 225 | Does the argument against an external dependency establish the existence of any explanatory ground? |
| [Metareligion as the Human Singularity (2018)](https://cosmosandhistory.org/index.php/journal/article/view/694), p. 331 | What extra premises connect the global description of reality to divinity? |

[sources.json](sources.json) contains direct PDF links and bibliographic metadata. The original publications remain at their source sites.

## Gödel and Scott as a comparison case

[Essence.lean](Essence.lean) formalizes the standard reading of Gödel’s 1970 definition. A property that can never hold implies every property vacuously. It therefore counts as an essence of every individual under that definition. A subset of the postulates then entails a contradiction. Scott requires an individual to possess its essence, which blocks this route.

[Scott.lean](Scott.lean) presents Scott’s five postulates explicitly. In this reconstruction all worlds share a fixed domain, accessibility is symmetric, and predicates may vary by world. Lean checks a one-world model, derives the necessary existence of some individual with every positive property, and derives modal collapse. Every true proposition holds in all accessible worlds. Neither the definition of positive properties nor the truth of these postulates about our world is established by that proof.

- [Benzmüller and Scott (2025), §§4.2–4.5, §5 and note 27](https://doi.org/10.1007/s00605-025-02078-x) compare the manuscript and revisions. Earlier notes include the missing condition.
- [Benzmüller (2026)](https://doi.org/10.1007/s11787-026-00432-7) gives an infinite countermodel for a related, repaired version limited to binary conjunction. That is a useful warning about bounded search.
- [Scott’s version in Isabelle/HOL](https://isa-afp.org/entries/GoedelGod.html) and [Anderson and Fitting variants](https://isa-afp.org/entries/Types_Tableaus_and_Goedels_God.html) provide machine-checked comparisons. The latter variants avoid modal collapse. Those Isabelle proofs are external references.

For the run instructions, see [CHECKS.md](CHECKS.md). For the original follow-up plan, see [initial-queue.md](initial-queue.md).
