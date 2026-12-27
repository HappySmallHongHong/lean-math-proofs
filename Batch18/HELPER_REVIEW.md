# Independent source-fidelity and lock review, Batch18

Reviewed 30 staged mathematical targets against the locally saved official primary PDF text (original paper/contest statement sections, not merely reported answers) and the actual Lean theorem statements. Strict compiler rechecking remains the root's independent responsibility; this report makes no claim to duplicate that compiler run.

## Geometry/CEMC

- Fryer 2010 4(d): exactly six-digit palindrome encoding; 900 possible leading digit tuples, injective value and 91-divisibility count. Source scope faithful.
- Fryer 2011 3(c): repeated two-digit product, single-digit stopping convention. All starts 10–99, terminal classification and sufficient iteration bound. The step function's extension outside 0–99 is immaterial since a product is at most 81.
- Fryer 2012 3(d): alternating row orientation irrelevant to sum; six consecutive integers, strict inequalities at 10,000 and 20,000. Exact range and count.
- Galois 2010 4(b): midpoint D; AE:EC=1:2 and AF:FD=3:1 are represented exactly, determinant area ratio and input area 17 yield 408.
- Galois 2011 3(d): normalized rectangle, equal BP/PT, heights, three specified squared lengths and line incidences; all equations follow directly from geometry. Equality of squared nonnegative lengths is the requested equality.
- Galois 2012 3(c): line through (2,6), positive intercepts and area 25; iff includes both slope witnesses.
- Hypatia 2010 3(c,d): side 4, equilateral E below AB as drawn, BE and AC intersection, horizontal PQ and triangle APE determinant. Faithful coordinate specialization.
- Hypatia 2011 2(d): all two-digit numbers, no 0/9, no multiple of 11; exact membership and sum.
- Hypatia 2012 1(c): orthogonal diagonals crossing at T; QR=51, PT=32, QT=24, QS:PR=12:11; all positive relevant edge/half-diagonal lengths. Perimeter matches.
- Hypatia 2012 3(c): integer abscissas of distinct vertices; right angle at Q as diagram, orthogonality dot product. Exact conclusion. The proof needs only P≠Q and R≠Q, weaker than pairwise distinct, harmless strengthening.

All ten geometry code files and nine source PDFs match the geometry worker's SHA256 manifests. Review of geometry EXCLUDED records confirms six uncounted reserves and generic methods not presented as novelty.

## Number/COMC

Verified exact statements in the official 2024 and 2025 CMS solution PDFs, both SHA256 manifests pass.
- 2024 A3: four clothing categories allowed color sets and three partitions into two pairs of different colors.
- A4: staggered even integer rows from 0, odd row middle n²−1, target n=101.
- B1: first n positive factorials (not including 0!), target remainder mod8; proved stronger n≥3.
- B3: all six pairwise distinctions, exact min/max constraints and five smallest possible sums.
- C1: all four parts; rational denominators and exact excluded trig domain. Stronger formulation via sin s≠1 and direct original-domain result.
- 2025 A2: precisely inclusive 10..500, decreasing digits; partition into two/three digit ranges.
- B2: nonnegative k, integral photos, exact 558 and proportions; k=0 included. Official second solution does handle k=0, so no new erratum claimed.
- B4: pairwise distinct nonzero coefficients in source; omitted nonzero assumption unnecessary for intersection proof, making result stronger. Actual finite sums and swapped coefficients, exact roots and uniform mean over unordered distinct positions. Source fidelity verified; separate strict compile still required.
- C1: all parts, actual base-digit encoding, quadratic roots interpreted hexadecimal and exact base bound for digits 24,2000.
- C3(a,b): digit block rotation with positive block lengths; leading suffix digit nonzero follows since d>1 cannot produce shorter number. Proof of divisibility and unboundedly many multiples; does not claim (c).

Number group had no code SHA file at review time and B4 log temporarily empty (worker actively validating). Current read hashes below are independent snapshots, not a claim worker's final lock or successful compiler run.

## Discrete/WFNM

Read original WFNM periodical PDFs for each source. These are published mathematical competition/educational problems, not newly discovered research propositions.
- Earthly 8: exact ball counts and three-color guarantee, sharp witness.
- Earthly 12: every distinct pair exactly once with 3/1/0 scores; exact one-fifth zero-team condition and five-team witness.
- Earthly 16: transferring tripled recipient amounts and conserved total each step; final (27,27,27) forces all states.
- Heavenly 2: gcd 999, lcm n!, positive numbers; minimal 37 with specific witness.
- Heavenly 17: two claims' truth values agree per inhabitant; injective ranks represented as permutations. Source exact and both uniqueness/existence.
- Heavenly 22: min digit sum among positive multiples of 777 then least such number; both proved.
- Kangaroo 2019 train: 18 carriages, total 700, every 5 consecutive total 199; answer middle indices 8,9 using zero-based indexing.
- Náboj P44: source meetings at noon, 2,4,5,6; car-relative affine trajectories and necessary nonzero relative velocity (distinct meeting events). Equation exactly determines 10/3 hours.
- Náboj P51: positive roots of stated cubic, right angle with hypotenuse c w.l.o.g., Vieta and Pythagoras match; attained explicit roots.
- Tutaj recurrence: source one-based positive sequence with first three terms 1; zero-based re-indexing and modular-state recurrence prove each positive modulus divides some term.

All ten discrete Lean files, ten logs and manifest pass its SHA256SUMS. The Heavenly17 companion and note also pass all three SHA entries. Independent source inspection of original H17 solution (printed p30/PDF p34) confirms increasing-hours/increasing-income witness fails and both extrema choices are reversed in exclusion proof (minimum hours among >10 candidates; maximum income among ten). Correct final answer remains 110; the main rank cardinality proof and distinct reverse-rank witness are faithful. The errata note correctly limits claims and is not counted as a main proposition.

## Additional bounded prior-art checks

Targeted public searches for COMC 2024 B1 factorial sum mod8, Heavenly22 digit sum (777,10101), Heavenly2 gcd/lcm (999,37), Tutaj divisibility recurrence and Kangaroo 18/700/199 found no exact published Lean formulation. Heavenly2 relates mathematically to the Kempner/Smarandache function, but indexed trureturing A094802 addresses prefix-lcm input specifically and explicitly does not claim arbitrary Kempner inputs. Generic factorial divisibility in Mathlib is a building block. Earthly20 accurately excluded because the explicit existing ATLAS decimal triangular repdigit classification directly subsumes the result. These are bounded, not global absence claims.

## Current source hashes (read independently)

### problems_geometry
```
cc5ebbbb5033064c33809c01ca26f32914f1796acd5bfb4c482838294521bc58  Fryer2010Q4d.lean
5e280e5e0491dc83f6f01ac4d8c46c23c6d5cb96e6f06de7668c817238086d90  Fryer2011Q3c.lean
5f8d31d523ae507095c2410ac79292a59449a4ae290d9db98b670c5414c6cec6  Fryer2012Q3d.lean
55535819f91cdbeb0026f679468cf710eef840981a4912ad860bef798d810861  Galois2010Q4b.lean
540cc52f2121ec371763644deba1ed87c045c823b4af12274f913ada8c0d2139  Galois2011Q3d.lean
06a33d32f4a04eeafaad7ba22240d45cb4ab5eb82d37544e4d8112abb7763a67  Galois2012Q3c.lean
a42d616648b47cdfdd0cfee1525ff81aca9c11943c1d63960e58829b67d28ae0  Hypatia2010Q3cd.lean
646d3de2a11cb170285537b812c818200b5d0fc95e3dcda7e87dfdee3e9054ea  Hypatia2011Q2d.lean
eb539f77b128ae1fd59e32fe176c5e6ee22012cd2974d3ced0ca1a2ba8a38c62  Hypatia2012Q1c.lean
ff20b9d2ef66da221550feba80c9d0fc121ca8936b28f37b0433af54fed60451  Hypatia2012Q3c.lean
```
### problems_number
```
b0d1c38311f96c75078e0053ae1bebd6714be37ea510aefbc722e4c98944fbf2  COMC2024A3.lean
f5cd9e2d640837920f6488d2d216f95065861983e0f8c0df5bbd40ea007d1648  COMC2024A4.lean
a11732eee1b56d911c87bbd9dfc6186bb547fac6b08b89f66b00b10aaad94f2b  COMC2024B1.lean
25472aaf59c013d112c0d41a90ad1fd1ed14d847a7959540d9dbc73f061591da  COMC2024B3.lean
dca71f92819ef760248782b9497b9e762a082fccd48b58a6e7d1793ddccc4ce8  COMC2024C1.lean
8263d97c0cdcf35723a16a9efeb8e6341f666d6435004bf0e1968b647416c382  COMC2025A2.lean
704fb3d82f6966b5cd669b3974e44af357996e0a755cb262838fcadc113e7ae0  COMC2025B2.lean
6d6a025ca3c14ce9e8ae1ec87a175a163320893fbb2a21e76a4fcb150d658882  COMC2025B4.lean
f88b2116525ca406ccba30176025d183db208950892cbb24c11b3e4d8462cbdc  COMC2025C1.lean
278dfd6b5fbb437b8e8058bb817b87345a5537589622bc6a41df1cf0fe017ca6  COMC2025C3ab.lean
```
### theorems_discrete
```
2d3d8ff3696c717dc83b2c69b3764020af9edeff52ec8c6d98a7037ee423a370  HeavenEarth2012Earthly12.lean
7e42fc42e7fd2b75028dc6a660dd389293e5babe21b26bad7abd2cf5a3af4221  HeavenEarth2012Earthly16.lean
8a857017aa7dd0b245b9ba781a27386a05aa49e89e288b73c3668fb415693410  HeavenEarth2012Earthly8.lean
67a8e409b690160f5eb99d52db00acd6efe585cd16239be48f1aa51723142869  HeavenEarth2012Heavenly17.lean
ba9064ec94e3282e71dd6f2ec0372ca47e517a4727a84190a2266e33e203680a  HeavenEarth2012Heavenly2.lean
af8bea7362064b177f663513003948590e14e7efa6dc09c0f045894b5f0c8339  HeavenEarth2012Heavenly22.lean
a055e3cb23d91b6200ef83e0cd7ba1ca25dc2787bdc483ab41e50ed61555df83  WFNMKangarooTrain2019.lean
d0db1899adc2a83c6aad53f3f349609b6be11e71eb1232142bf0a429f4045332  WFNMNaboj2015P44.lean
b300ae125c5012cbd1f90e49403a54e5bc215f6a6906e0c3e4450b07bf348641  WFNMNaboj2015P51.lean
d4cacfbf0b500f0cd28d1ae7b695305a011982da5b5b95ba4e93f51fe1e8dfad  WFNMTutajRecurrence.lean
```
