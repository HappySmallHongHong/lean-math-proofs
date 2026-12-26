# Independently verified local correction (not a main counted proposition)

*Crux Mathematicorum*, 46(10), Dec 2020, p.483, MA96(b),
[original](https://cms.math.ca/wp-content/uploads/2021/01/CRUXv46n10.pdf#page=4).
The problem explicitly allows both positive and both negative ordinates
a,b. The [published solution, 47(5), pp.227–228](https://cms.math.ca/wp-content/uploads/2021/06/CRUXv47n5-b.pdf#page=11)
credits William Alexander Digout and gives radius (a+b)/2 without absolute
value. The printed formula on page 228 was also checked visually against
the PDF page image. Its derivation omits the negative-ordinate case. This is incorrect:
a=−1,b=−9, center (3,−5), radius5 satisfy the geometry, yet the displayed
formula is −5, not a positive radius.

With distinct ordinates a,b of the same nonzero sign, the corrected
radius is |a+b|/2 and center (sqrt(ab),(a+b)/2). In the algebraic model,
center (u,v) and positive radius r satisfy u>0, r=|v|, and
u²+(v−a)²=u²+(v−b)²=r². Subtraction gives
(a−b)(a+b−2v)=0. Distinctness forces v=(a+b)/2, so r=|a+b|/2.
The first circle equation then gives u²=ab, and u>0 selects the
positive square root. The Lean companion proves all three equations, their sufficiency for
positive u and r, and existence at the stated corrected center and radius
when ab>0 and a≠b. It also verifies the negative-ordinate counterexample.

A separate wording clarification: the problem as written does not explicitly exclude
a=b (the solution adds |a|<|b|, a distinctness assumption). If coincident points are allowed, the center/radius are not unique: for a=b=1, both center (1,1)
radius1 and center (2,5/2) radius5/2 satisfy the same tangent-circle
conditions. The companion verifies both examples.

The positive example in MA96(a) (a=1,b=9, center (3,5), radius5) remains
correct. This is a local correction of the published general-case answer,
not a claim of new research mathematics.

[Lean companion: CruxMA96Radius.lean](CruxMA96Radius.lean). All five dependency reports passed strict verification. Targeted public searches for the problem number, radius and published correction on 2026-12-26 located the original and solution, but no official correction. The coincidence issue is a clarification rather than a second confirmed error; no author or publisher was contacted.
