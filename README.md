# Sharp four-cycle supersaturation on q²+q+1 vertices

For sufficiently large even q and integer t with 0 ≤ 2t ≤ q, every simple graph on q²+q+1 vertices with q(q+1)²/2+t edges has at least t(q−1) four-cycles. Equality holds precisely for extensions of a polarity graph with q(q+1)²/2 edges by a matching of t edges on its absolute points. For sufficiently large powers of two the minimum is attained for every such t.

## Statements

Companion manuscript: Yeongjun Kim, *Sharp four-cycle supersaturation on q²+q+1 vertices*, December 2026. Identify this edition by the PDF digest in formalization.yaml. He, Ma and Yang asked for the minimum in [Question 10.5, page 38](https://arxiv.org/pdf/1912.00986v1#page=38). The equality criterion is a further result.

* GridHMY.full_interval gives the exact minimum and its attainment on labelled vertices for powers of two.
* GridHMY.powers_of_two adds the characterization of every minimizer at the same threshold, as in Theorem 1.1.
* GridHMY.even_full_classification gives Theorem 1.2 on arbitrary finite vertex types. The threshold is existential. A polarity graph of the required size need not be given or known to exist.

The statements include t = 0. The paper starts at t = 1. The edge count fixes the size of the matching. Four-cycles are not required to be induced. The comparison is confined to the two main results. It does not certify the exposition, asymptotic steps, priority, auxiliary comparisons with previous work, or the separate problem on one additional vertex.

## Verification

Use Lean 4.37.0 and the locked dependencies. From the project root, run `lake exe cache get` to fetch cached Mathlib artifacts, then `lake build`. The default targets are Challenge and Solution. The former specifies three statements, the latter proves them. The three placeholders in Challenge.lean specify the questions. No solution depends on the challenge module. Solution.lean imports HMY.EvenFull and instantiates the explicit graph definitions. Its transitive project dependencies contain the proof. The formal proof uses finite estimates and differs in organization from the paper. The comparator checks three theorem statements. The definitions of spectrum, matchingExtension and classifies are fixed in the challenge. There are no definition holes.

## Authorship

Yeongjun Kim directed the work. OpenAI ChatGPT and Codex assisted with research, proof development and exposition. Claude Code reviewed drafts and suggested changes to the exposition and proof structure. This statement makes no claim of independent human verification.


## Local checks and reproduction instructions

The complete 317-module HMY dependency set includes HMY.EvenFull and HMY.EvenStability. The project also supplies the two files defining the comparison. The following paragraphs describe local checks only. No result from the independent registry checks is claimed. The proof uses finite estimates and does not certify the paper's limiting arguments as written.

The local audit used Lean 4.37.0 and Mathlib b19a33db3379. It compiled those 317 modules from source and replayed them and Solution with leanchecker. It checked the axioms of the five main declarations, including both HMY source theorems. A separate local script compared three statement types and three exposed definitions between isolated module imports. No external verification or independent replay of Mathlib is claimed here.

After the build, run `lake env leanchecker -v HMY Solution` for the project kernel replay. For the axiom check, make a separate Lean file that imports Solution and uses `#print axioms` on each GridHMY declaration listed above, HMY.full_interval and HMY.even_full_classification. Check that only propext, Classical.choice and Quot.sound occur.

The additional local comparison used a separate review script. It imported Challenge and Solution into distinct environments, compared the types of the three targets and checked the bodies of spectrum, matchingExtension and classifies. The audit script and the local module manifest are private review records. The project supplies the inputs to reproduce the checks. The names for independent comparison are recorded in comparator.json. The metadata's zero placeholder count concerns the solution, excluding the three intentional proof placeholders in Challenge.

To reproduce the module fingerprint in Appendix C, hash the exact bytes of each .lean file under HMY with SHA-256. Map dotted module names to the lowercase hexadecimal digests. Encode the map as UTF-8 JSON sorted by key with two spaces of indentation and one trailing newline. Its SHA-256 digest is 5ea2a21dfa59bc76572333a13cff690b3553acf617828115c38ad4dff36a2a9c.

## License

The intended licenses are Apache-2.0 for the Lean sources and CC BY 4.0 for the separate manuscript.
