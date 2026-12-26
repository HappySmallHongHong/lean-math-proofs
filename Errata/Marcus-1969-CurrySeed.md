# A seed-string typo in the proof of Proposition 3

**Source:** Solomon Marcus, *Contextual Grammars* (1969), [ACL Anthology C69-4801](https://aclanthology.org/C69-4801/), printed pp. 3–4, [primary scan](https://aclanthology.org/C69-4801.pdf#page=4). Proposition 3 begins on p.3 and the proof continues on p.4. The two pages were checked visually, independently of the imperfect OCR. No formal erratum was found in a bounded title/author/Proposition 3 search on 2026-12-26; this observation is not author-confirmed.

The Curry language specified on p.3 comprises the words a followed by n copies of b, n=1,2,… (the exponent belongs only to b). The proof on p.4 specifies the single seed word a and single context (empty word,b). Under the source's unrestricted external derivation this grammar generates exactly a followed by n copies of b for **n≥0**, since zero steps preserve the seed and every step appends one b. In particular, its language contains a, which is not in the stated Curry language. It does not fail to generate ab; its problem is precisely the additional seed word.

The corrected construction replaces the seed a by ab, leaving the context unchanged. Starting with one b, induction on derivation length proves every generated word has at least one b and no other letters besides the initial a and the b's; conversely a word with n≥1 b's is obtained by n−1 steps. This repairs the proof of Proposition 3 and does not refute the proposition itself.

Proposition 4 on p.4 is a separate result using a matching number of a's and b's; its printed construction already has seed ab and context (a,b), and is not the subject of this correction.

The [independently checked errata companion](ExternalContextualGrammar.lean) establishes the general least-closure and growth properties, `printedLanguage` and `correctedLanguage` exact derivation equivalences, the `printedCounterexample` witness, and the distinct `balancedLanguage` example. Its declarations are checked in [separate verification](VERIFICATION.txt). The public CSLibFrontier [contextual grammar formalization](https://www.cslib.io/cslib-frontier/CslibFrontier/Computability/Languages/ContextualGrammar.html) pre-dates this bounded search, so this module is not counted as a new axiomatic-system study. The separate correction only addresses the cited seed typo.

中文：第3命题的证明中种子串 a 应改为 ab，右侧追加 b 的上下文不变；原构造多包含 a（零步）。第4命题的平衡字串例子与此不同，不需要此处修订。
