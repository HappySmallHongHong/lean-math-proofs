# Batch 08 — twenty specialized axiomatic systems

Original Lean 4.19 encodings of sourced definitions and elementary derived statements, NOT proofs of postulated axioms or claims of mathematical novelty. Model witnesses prove only specific realizability. Scope restrictions noted explicitly. Sources are in each module header. Search result is conditional on screened public sources and library snapshot.

| Module | Framework/scope | Derived results | Concrete model | Source |
|---|---|---|---|---|
| AbstractClone | Fujii abstract clones; projections and simultaneous substitution | renameCompose, renameSubstitute | projection clone Fin n | https://arxiv.org/abs/1904.08541 |
| AsymmetricNorm | nonnegative positive-homogeneous subadditive gauge, two-sided separation | symZero, symTriangle, symNeg | positive part of real x, asymmetricWitness | https://www.mathnet.ru/links/cb556fb98d3ddcf0cffa90521c3f21b8/im9660_eng.pdf#page=2 |
| BishopTopology | Petrakis BS1–4; bounded-interval scalar continuity | negCont, sub | all real-valued functions on Bool | https://edoc.ub.uni-muenchen.de/18822/1/Petrakis_Iosif.pdf#page=11 |
| ChamberSystem | chambers with indexed equivalence relations | appendGallery, reverseGallery, residueTrans | Bool square and squareGallery | https://www.maths.usyd.edu.au/u/athomas/papers/CommDensRAB.pdf#page=6 |
| ConeNormQuadrant | positive-quadrant value cone ℝ² specialization | scalarSep, scalarTriangle | coordinate absolute values on ℝ² | https://journals.najah.edu/media/journals/full_texts/6_61w1g3w.pdf#page=3 |
| DempsterMassFunction | basic probability assignments over all subsets of a finite inhabited frame | twoMonotone | Bool, unit mass on entire frame | https://www.glennshafer.com/assets/downloads/articles/article48.pdf#page=1 |
| FNormSpace | F-norm with contraction and scalar continuity at zero | neg, reverseTriangle | absolute value on ℝ | https://www.degruyterbrill.com/document/doi/10.1515/dema-2006-0417/pdf#page=3 |
| FundamentalSymmetrySpace | algebraic real indefinite inner product with admissible involution; not completeness | hSym, hIsometry, hAdd | Lorentz sign form on ℝ² and sign flip | https://doi.org/10.1007/s00023-025-01647-y |
| FuzzyEntropy | De Luca–Termini entropy axioms, normalized two-element scope | halfwayRaises | sum of min(x,1−x) over two grades | https://sipi.usc.edu/~kosko/Fuzzy_Entropy_conditioning.pdf#page=3 |
| FuzzySimilarityMeasure | Definition 13, two-element universe | nested | one minus mean absolute difference | https://digibuo.uniovi.es/dspace/bitstream/10651/46270/1/New_measures.pdf#page=5 |
| GeneralizedDeviationMeasure | Rockafellar–Uryasev, finite nonempty full-support sample space | convex, differenceBound | range on two states (absolute difference) | https://pubsonline.informs.org/doi/pdf/10.1287/educ.1080.0052#page=8 |
| InformationFlowClassification | Barwise–Seligman classifications and infomorphisms | transfer, compose, flipTwice | Boolean equality classification with flip | https://cseweb.ucsd.edu/~goguen/pps/ifi04.pdf#page=15 |
| KrepsMenuPreference | finite nonempty menu flexibility, redundancy-extension axiom | redundantUnion, persistentIndifference | preference for inclusion of true | https://www.gsb.stanford.edu/faculty-research/publications/representation-theorem-preference-flexibility |
| LabelledValuationAlgebra | A1–A6 labelled valuation algebra with finite variable sets; subset projection | elimination | finite domains and Nat addition | https://ipg.idsia.ch/preprints/zaffalon2020a.pdf#page=24 |
| ModalTransitionSystem | may/must transition relations, modal refinement | compose, implements, reverseFails | one required or optional transition model | https://maude.sip.ucm.es/~miguelpt/papers/mts-cc.pdf#page=4 |
| Preclone | Ésik–Weil arity-ranked ordered substitution, valid slot lists | unaryComposition, unarySubstitution | natural numbers with sum ranks | https://orbilu.uni.lu/bitstream/10993/3243/1/Preclones.pdf#page=2 |
| RatzOrthogonalitySpace | Rätz O1–O4 on real plane, det independence and Thales axiom | orthSelf | Euclidean dot product and square-root Thales witness | https://www.math.ubbcluj.ro/~nodeacj/download.php?f=162-esh-abb-1279-Final.pdf#page=1 |
| ScottInformationSystem | Scott finite consistent neighborhoods and entailment | weakening, finitePropagation | all finite subsets consistent; membership entailment on Bool | https://www.math.unipd.it/~basilio/4WFTop-revised.pdf#page=2 |
| SpanierQuasiTopology | compact Hausdorff probes, finite jointly surjective continuous maps, one universe | product, productUniversal | all probes into Bool | https://cj-xu.github.io/talks/xu-4wft.pdf#page=9 |
| WeaklyDistanceRegularDigraph | Comellas directed intersection-distance regularity, not standard Damerell or undirected | noShorter, twoStepRegular | directed 3-cycle, finiteReg kernel decide | https://web.mat.upc.edu/francesc.comellas/old-files/wdrd/wdrd-web.html |

No confirmed independent paper error identified for this set. See [local screen](axiom-local-screen.md), [public screen](axiom-public-screen.md), [excluded candidates](axiom-excluded.md) and [verification](VERIFICATION.txt).
