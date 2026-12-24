# Round 8, referee C: twin arms, kites, crossing arcs, isolated rings, unwinding, thick packets

Text under audit: `r8/p2/stage2.tex` (288 lines, version of Dec 24 05:45). Line numbers refer to it. I read the author's notes only after I had finished my own check. Scripts: scratchpad `r8/ref/c/` (floating point, not certified). They are tests, not parts of a proof.

## 1. Verdicts

| statement | verdict | comment |
|---|---|---|
| lem:twin (1)-(3) | PASS | degree recomputed on paper and numerically |
| lem:kite | PASS | same |
| thm:kitearc | PASS | all 8 faces checked |
| thm:kitecentre | PASS | all 8 faces checked, also after the exchange of names |
| thm:twinarc | PASS | one clause to add in the Hex step (R5) |
| thm:cross | PASS | Step 3 correct; contains thm:ring; compatible with thm:phase(2), see section 3 |
| thm:rings | PASS | (1) is weaker than what rem:left uses, repair R3 |
| cor:tworings | PASS | hypothesis R_{k+1}<=0.49R_k is automatic for disjoint rings (R6) |
| prop:unwind (1)-(4) | PASS | (4) holds for every choice of angles; two clauses to add (R7) |
| prop:thickfermat | PASS | 1/4 of the pitch confirmed |
| text after thm:twinarc (l. 150) | GAP | omits hypothesis (a); "function of |v_0|/R up to O(w/R)" is false; R2 |
| l. 216 | GAP (small) | the disc for L changes too; R4 |
| rem:left | GAP | "double strand" is not proved by (1) as stated; R3 |
| rem:sweep (a) | GAP: wrong formula | h_k is wrong; R1 |
| rem:sweep, last paragraph | GAP: misleading | N_k=0 with non-monotone f_k is allowed and does straighten the case that is left; R1 |

No FATAL error. None of the gaps affects a numbered lemma, theorem, corollary or proposition: they are in remarks and connecting text.

## 2. Line by line

**l. 6-17.** All identities recomputed: (twinout), (twinin), (kiteid), monotonicity of phi, bounds 0.99y and -0.9y (true constant 0.948). Correct.

**lem:twin.** Sides a=0, a'=0: |v_2|^2=2|v_1|^2, |v_3|^2=|v_1|^2 (resp. exchanged), needs R<sqrt2(R-w), true for w<=R/4. Side a=1 in (1): v_0=(1+eps i)v_3-eps i v_2, correct. Side a=1 in (2): r'^2>=R^2-6wR+4w^2>=(R-4w)^2 since w<=R/6. The bound rr'>=0.95R^2 is true (0.9503), but only with r'^2>=r^2-2wR; with r'>=R-4w one gets 0.94 (M1). Resulting window: eps*delta within 2.23w/R of 0 or pi/2, so 3w/R is safe. The homotopies preserve the hypotheses (the set in (2) is star-shaped and contains k). Model: x^2(1+2phi)=R'^2, solution on the segment iff 2phi>=R'^2/r^2-1, which is <=2.06w/R<5.94w/R. Jacobian 4x^2(3-2kappa), kappa<=sqrt2. The angular part gives the factor (2 pi n R')^2>0, so all n^2 zeros have one sign. (3): the interval arithmetic with 4.61 and 3pi/2-0.03=4.682 is right.
Numerical degree (signed count of all squares on random polygons): (1) with w=R/4, n=1,2,3,-2: 1,4,9,4 for both eps in 16/16 cases. (2), n=1,2 and delta=0.04,0.8,1.5,1.62,3,4.6,4.75,6.2: degree n^2 or 0 exactly as predicted in 16/16 cases, for both eps.

**lem:kite.** b=0: 1.94<1.9602; b=1: 2.0164>2; a=0,1: the distance of v_0 from the line R v_2 is <=w/1.3. The two components of C\D are on different sides of every line R u, u in J. Model and triangular Jacobian correct. Directions: quotients in [0.79/1.79, 1.79/0.79], arctangents in [0.4156,1.1552]. Numerical degree +-n^2 for n=1,2,-3 in 12/12 cases.

**thm:kitearc, thm:kitecentre: the eight faces.** Unknowns a,b,t_1,t_3; Phi_1 belongs to a, Phi_2 to b, Phi_3 to t_1, Phi_4 to t_3.
- a=1: 2v_0 x v_2=2y(p_1 x u)>2.6Rw, and |r'^2-r''^2|<=R^2-(R-w)^2<=2Rw. Phi_1>0.
- a=0, kitearc: Phi_1<-0.6Rw<0. kitecentre: v_0=0, Phi_1=r''^2-r'^2<0 by separation. If p x u<0, the exchange of names turns both signs around. Correct.
- b=0: Phi_2<=(0.25+1.69-1.9602)R^2=-0.0202R^2<0 (this uses w<=R/100). b=1: Phi_2>=0.0164R^2>0.
- t_1=0,1 and t_3=0,1: theta-beta_0=-pi, +pi, while the principal value of arg(v_j/u_0) is in (-pi,pi). It is continuous because v_j/u and u/u_0 are both in the open right half plane; y+x-+z>=(1.3-0.7072)R>0.
- "Variation >=4pi" is what is needed for a full turn that starts in a prescribed direction (2pi would not be enough), and the piece may be run backwards. Correct.
- At the zero |v_1|=r', |v_3|=r'' and the arguments agree, so v_1=sigma'(t_1), v_3=sigma''(t_3). All vertices are on gamma: v_0 in L (|z|<=R/2), v_2 in E (|z|>=1.3R), v_1,v_3 in the ring. |v_1-v_0|>=0.49R, so the square is not degenerate.
- 0 on gamma is not needed for kitearc. Injectivity of gamma is never used.

Tests: random L, E, sigma with repeated back-running by up to 4pi, variation exactly 4pi, openings up to 3.1, end points of L at distance 1.0-3 w from the cone: 170/170 squares (kitearc, smallest side 0.59R); 310/310 (kitecentre, with L inside the cone except for its end point at distance 1.02w).

**thm:twinarc.** The set {|h-2pi|<eta} contains a path from p=0 to q=1 (Hex; the corner is a degenerate side, see R5). G_s has winding number 1, Theta(0)=0, Theta(1)>=2pi(M-1)-eta. eps depends only on J,J', not on s, and the degree is +-1 for every s. The connected set S exists. Angles: phi(eps*vartheta)<0 because |v_0|<=R-2w<|v_3|; not both vertices in the gap, since |v_0|>=|v_3|-2eta R; S=S_2 or S=S_3. The four quotients v_0/v_2, v_1/v_2, v_0/v_3, v_1/v_3 recomputed: correct. Modulus >=0.400. arcsin(1.02w/(0.39R))<=2.62w/R<=3w/R. So the branches have length <=pi+6w/R and the conclusion follows with 6w/R+4eta<7w/R. The projection of S to a is an interval whose points all belong to squares, so k(I) is in the annulus. The same holds for a'.
Tests: M=2, one arm with variation <pi-0.08 in the annulus, the other arm arbitrary (up to 20 rad), arbitrary winding below 0.39R, separation angle down to 0.05, sigma wild: 550/550 squares.
Is the second alternative real? Candidate: both arms Fermat spirals up to r*, then radial, sigma with the same law and any phase. The algebra of thm:F excludes squares with v_0,v_1 both on the spiral parts, for every phase. But in 48/48 cases there were 5 or more squares at the junction r*. So I have no example for the second alternative either. The theorem is correct as an "or"; it should not be described as sharp.

**thm:cross.** Step 1: |x|<=1/42, |y|<=1/21, h>=0.9743, |z|<=0.0547, |delta_j|<=0.0562<0.06 (random maximum 0.0501). Step 2: the residues modulo 2pi, the gaps and c_3+g<=4piN+4pi+0.12 checked by hand for both parities and by machine for N<=59. Step 3, claim: at a zero of F_2,F_3,F_4 with t_i=a we have |theta(t_j)-theta(a)-(c_j-c_i)|<0.12, so |theta(t_j)-theta(a)|>omega excludes [a,c], and theta(t_j)<theta(b)-omega excludes [d,b]. This is correct for every i, also if c_j<c_i. (-1)^{i-1}H<=(3nu-mu)m<0, and symmetrically at b. So nothing about theta on [c,d] is needed, only the net angle. The homotopy to (theta*,rho*) keeps all inequalities (they are convex). The set Z* is one arc with ends t_1=a and t_3=b. H vanishes on its whole middle part, which is harmless, since only the boundary matters. hat H is strictly increasing, the linear part has trivial kernel, the degree is +-1.
It contains thm:ring: omega=Omega and Theta>=7piN+10-2Omega>=5piN+10>=4piN+13 for N>=1; for N=0, omega=0, the tuple (0,pi/2,3pi,3pi/2) works, 3pi+0.12<10. c>a and d<b are automatic in thm:ring, since |rho(a)-m|=m/21>m/70.
Tests at the threshold (Theta=11, omega=1.4; Theta=4pi+13, omega=pi; nu up to 0.995 mu/3; ends turned against the net angle by omega; back-running in the middle up to about 30 rad): 412/412 and 400/400 squares. Controls with monotone theta and a violated hypothesis (Theta=9, omega=0; Theta=11, omega=4; Theta=55, omega=20): 0 of 12 each. So neither the net angle nor the smallness of omega can be dropped.

**thm:rings.** (1): thm:twinarc with M=2 gives variation >=pi-7w/R>=3.118>3 in both arms, impossible in a cone of opening 1. (2): R^2<=1.0067m, nu=1/70 allows 1.0143; the part of K_i after the last point with |z|^2=20m/21 and the part of E_i are in cones of opening <=1, so omega=1. (3),(4): E_i starts in |z|<=R and ends on |z|=1.42R. Correct. "Isolated" is defined precisely and used consistently. No contradiction with Gamma_T: it has an empty core, and it never goes below its limit circle, so it does not cross a ring. No contradiction at a smooth point: there (W) fails for small R.

**cor:tworings.** 0.9966*cos(1/2)=0.8747>0.87; the two points orthogonal to the middle of J_1^* are in different components; L in |z|<=0.49R. 1/0.87=1.1495. Last claim: R''/2>=0.498R_k>0.49R_k and w''<=w_k/[M_k/2]. Correct.

**prop:unwind.** (1) All maps preserve |z|, so they are homeomorphisms also at 0 and move points of |z|<R_K by less than 2R_K; convergence is uniform in the given parametrisation, as thm:canon(2) requires; area and measure are preserved. (2) Twists commute; T_1...T_{K-1} is C^1 with compact support of (T-id) and is the identity near 0 because N_k is an integer; r|g'|<=2pi*3. Lipschitz images keep finite p-variation; cor:LR covers p<2. chi_k exists since 3 log 2>1. (3) T^*lambda=lambda-(1/2)r^2f'dr; sign and jump between pi|N_k|s_k^2 and pi|N_k|R_k^2 correct. (4) Correct for every choice of psi^{(K)}: a square with all vertices in |z|>=R_K would be on gamma; if all vertices are in |z|<=s_{K-1}, S_{m,K} is constant on them, the angles change primitives by at most (3pi/2)R_K^2, U_m is continuous and the parameters collapse, so the action tends to 0 modulo pi, against 0<a^*<pi. So "one vertex in |z|<R_K on a changed part and one in |z|>s_{K-1}" is right.

**prop:thickfermat.** F''=0 against 2p^2; N, w, p, wN/R recomputed; sum(-1)^k e_k is in 1/2+Z; the value p(R-pj)-p^2q agrees with thm:phase. rho''=-rho'^2/rho, sagitta p^2n^2/(8R), at w_n n=2R exactly p/4. Numerically 0.2504 (lambda=1e-6) and 0.25004 (lambda=1e-8) pitches. The last paragraph (l. 288) agrees with thm:S and cor:turns.

## 3. Compatibility of thm:cross with thm:phase(2), Fermat and Gamma_T

- *Constant-speed arm.* Suppose the whole passage from (1+mu)m to (1-mu)m is at constant speed. The angle is proportional to the change of sqrt(rho). For mu=1/21, nu=mu/3 the two outer parts have 0.328 and 0.339 of the net angle. So omega>Theta/3. But (i) needs omega<=1.4<=0.13 Theta, and (ii) needs omega<=pi N<=(Theta-13)/4. The hypotheses exclude this arm.
- *Constant-speed thin ring (wN<2R) with radial exits.* Here omega is small and the theorem gives squares, although thm:phase(2) says that the ring has none. Both are true: every square has a vertex on an exit. Checked: N=6, w=0.002 and 0.02, N=12, w=0.005: 0 squares on the ring alone; 70, 70 and 572 squares with radial exits. For N=6 all of them, and for N=12 all 100 that were printed, have a vertex on an exit.
- *Exits without squares (cor:notrap, thm:free, prop:corridor).* These exits keep almost the speed of the ring, or make at least about N/2 further turns. Then omega is again about a third of Theta or more. No contradiction, and thm:cross is consistent with the corridor.
- *Fermat.* rho is affine in theta, omega>=Theta/3. *Gamma_T* never goes below its limit circle.
The text should say the first two points (R8), since every reader of Part VII will ask.

## 4. Not vacuous: explicit Jordan curves

R=1, w=1/300.
1. (Net winding.) Sigma_1(t)=(1-w+wt/3)e^{2 pi i t}, 0<=t<=5/2, Sigma_2=-Sigma_1, K_1=[0,1-w], K_2=-K_1, E_i radial from the end of Sigma_i to |z|=1.45, closed by the upper half of the circle |z|=1.45. This is a Jordan curve (checked: 0 self-intersections); A(1,w) is an isolated ring, with cones of opening 0 and variation 5pi. It satisfies the hypotheses of thm:twinarc and thm:cross. If the core segment is replaced by the graph y=0.1 sin(2 pi x), |x|<=1/2, it also satisfies those of thm:kitearc, and there are kites (checked). It has squares with v_0 in K_1, v_1 in K_2, v_2,v_3 in Sigma_1, as thm:twinarc says; e.g. side 0.8915, v_0=0.4456, v_1=0.4456+0.8915i.
2. (Net angle 0, new.) Sigma_1(r)=r exp(i(vartheta(r)+0.7(r-1+w)/w)) with vartheta going linearly from 0 to 5pi and back to 0 on [1-w,1]; Sigma_2=-Sigma_1, K_i as before, radial exits in the directions 0.7 and 0.7+pi, closed outside. No earlier theorem applies (net angle 0.7). L=K_1 u K_2 in |z|<=1/2 crosses the double cone over the exit. There are kites with v_0 in L, v_2 in E_1, v_1,v_3 in Sigma_1 and squares as in thm:twinarc (checked; a polygon with 6000 points on each Sigma_i has no self-intersection).
Such an example should be in the paper (two lines).

## 5. Required repairs (full text)

**R1 (rem:sweep(a) and last paragraph).** The formula for dA/dpsi_k omits the motion of the vertices. With X=-chi_k d/dtheta the velocity field of the twist, dA/dpsi_k=sum(-1)^j[d_psi U-lambda(X)](v_j), because sum(-1)^j lambda(dot v_j)=0. Here d_psi U=int_r^inf (1/2)rho^2 chi_k' and lambda(X)=-(1/2)r^2 chi_k, so the bracket is -int_r^inf rho chi_k d rho. Numerical test on a closed curve: dA/dpsi=-0.3763; text formula +0.0420; corrected formula 0.3763 (up to the common sign). Replace "with $h_k(r)=\int_r^\infty\frac12\varrho^2\chi_k'\,d\varrho$" by
> with $h_k(r)=\int_r^\infty\varrho\,\chi_k(\varrho)\,d\varrho$, the Hamiltonian of the twist (the primitives change by $\int_r^\infty\frac12\varrho^2\chi_k'\,d\varrho$, and the motion of the vertices along the curve contributes $\frac12r^2\chi_k(r)$)

Last paragraph: replace the sentence "In the case that is left ... straightens them." by
> In the case that is left in Remark~\ref{rem:left} the net angle of the arms is bounded, so no twist with a large $|N_k|$ straightens them. One can take $N_k=0$ and a function $f_k$ that is not monotone, which turns the middle of the ring forward and is $0$ on both sides. Then Proposition~\ref{prop:unwind} applies if the curve without this winding has finite $p$-variation, $p<2$; $S_{m,K}$ jumps at $A_k$ by $\pm\int_{s_k}^{R_k}\varrho f_k\,d\varrho$. But again it gives only necessary conditions.

(The jump: int (1/2)rho^2 f_k' = -int rho f_k for f_k=0 at both ends.)

**R2 (l. 150).** Replace the paragraph by
> So if the two arms come to a ring with $M$ turns around a point of the curve in different directions, as in (a), they force a square, unless \emph{both} make at least $M-\frac32$ turns, up to $O(\frac wR)$, also in the annulus \eqref{eq:annN} directly below it. In addition they have to do this together: on $S$ we have $\bigl||v_0|^2-|v_1|^2\bigr|\le2wR$, and the angle $\delta$ from $v_0$ to $v_1$ satisfies $|v_0|^2(1+2\phi(\eps\delta))=R^2+O(wR)$. We do not know an example under (a) in which the second alternative is needed.

Reason: phi takes every value on (pi/2,2pi) twice (it is symmetric about 5pi/4), so delta is not a function of |v_0|/R, and near |v_0|=(sqrt2-1)R the error is O(sqrt(w/R)), not O(w/R).

**R3 (thm:rings(1), rem:left).** As stated, (1) compares cones of opening up to 1 over the whole range |z|>=(sqrt2-1)R-2w. This does not say that the arms "enter together". The proof gives more, because (a) of thm:twinarc concerns only R-4w<=|z|<=R-2w. Replace (1) by
> (1) The arms enter together: let $J_i^\circ\subset J_i$ be the smallest arc that contains the directions of all points of $\gamma_i$ with $|z|\ge R-4w$ up to its first point with $|z|=R-2w$. Some direction in $J_1^\circ$ and some direction in $J_2^\circ$ make an angle $\le\frac{3w}R$.

and begin the proof with "(1) Otherwise Theorem~\ref{thm:twinarc} with $M=2$, $J=J_1^\circ$, $J'=J_2^\circ$ applies ...". In rem:left replace "By the theorem, near each ring the curve is a \emph{double strand}: the two arms enter the ring together, wind up and unwind again, up to a net angle below $11$." by
> By the theorem, the two arms enter each ring together, in the sense of (1), and what they wind up in the ring they unwind again, up to a net angle below $11$. If the arms are radial just below the ring, they are a \emph{double strand} there. The two exits need not leave the ring in the same direction.

and "If the exits are straight, this hairpin is straight" by "If the exits are radial, this hairpin is straight" (a straight exit that is not radial has directions in a cone of positive opening).

**R4 (l. 216).** Replace by
> In (3) and (4) one can replace $w$ by the width $w'$ of any thinner ring $A(R',w')\subset A(R,w)$ that contains the required arcs, if at the same time $|z|\le\frac R2$ is replaced by $|z|\le\frac{R'}2$.

(cor:tworings already does this correctly.)

**R5 (thm:twinarc, l. 131).** Two clauses. "Let sigma ..." -> "After shortening $\sigma$, changing its direction and rotating the plane let $\sigma:[0,1]\to A(R,w)$ ...". After "to this corner." add "(Near the corner $h>2\pi+\eta$; cut off a small triangle there, so that $T$ becomes a quadrilateral.)"

**R6 (cor:tworings, recommended).** The condition R_{k+1}<=0.49R_k is automatic. Add after the corollary:
> For disjoint isolated rings the condition $R'\le0.49R$ holds automatically. Let $R'<R-w$. The arc in (W) for $A(R',w')$ is on $\gamma_1\cup\gamma_2$ and in $|z|<R-w$, so it is in $K_1$ or $K_2$. If $R'-w'\ge(\sqrt2-1)R-2w$, it would be in a cone of opening $1$, which is impossible. So $R'<\frac{300}{299}(\sqrt2-1)R<0.42R$. Hence disjoint isolated rings around a point of a square-free curve satisfy $R_{k+1}\le1.15\,w_k<\frac1{260}R_k$.

**R7 (prop:unwind).** (3): say that U_K is a function on R with U_K(t+1)=U_K(t)+-pi, and in the proof after "in q-variation, p<q<2" add "with bounded $p$-variation; then $T$ of these curves has bounded $p$-variation and converges uniformly, hence also in $q$-variation". (4): "inscribe squares $Q_K$ with $|\mathcal A(Q_K)|\to a^*(\gamma)$ modulo $\pi$ and up to sign" -> "inscribe squares $Q_K$ whose actions are $\pm a^*(\gamma)+o(1)$ modulo $\pi$". Say that (4) keeps the hypothesis of (2).

**R8 (rem:crossring).** Add
> The theorem does not contradict Theorem~\ref{thm:phase}(2). If an arm passes from $(1+\mu)m$ to $(1-\mu)m$ at constant speed, at least $\frac13$ of the net angle is on one side of the middle part, so $\omega\ge\frac13\Theta$, against (i) and (ii). If a thin constant-speed ring has short exits with small angle, the theorem applies, and there are squares; they all have a vertex on an exit, since the ring has none.

## 6. Misprints and small points

- M1, l. 38: "Moreover rr'>=0.95R^2": add "since r'^2>=r^2-2wR>=0.94R^2" (from r'>=R-4w one gets only 0.94).
- M2, l. 46: Delta in (3w/R, 4.61): the true bound is pi/2+0.03+3=4.601; fine.
- M3, l. 85: say "with two turns of one arm".
- M4, l. 200: (W) "contains an arc": the arc is then in Sigma_1 or in Sigma_2; say so.
- M5, l. 219: "one arm crosses A(R_k,w_k) with monotone radius and angle on an arc of M_k>=4 turns" -> "one of the arms contains in A(R_k,w_k) an arc of M_k>=4 turns with strictly monotone radius and angle" (nothing has to cross).
- M6, l. 262: "every cut from Proposition prop:shortcut": it has 10 cuts; say "each of the 10 cuts".
- M7, l. 226: "with infinitely many isolated rings": add "pairwise disjoint".
- LaTeX: compiles inside the manuscript; no undefined references, no labels in common with the manuscript or with the files in p1 and p3.

## 7. Significance

*Newly excluded for a square-free curve*, for a thin round ring (w<=R/300) around a point 0 of the curve whose arms are nearly radial in 0.41R<=|z|<=R-w and in R-w<=|z|<=1.42R ("isolated"):
- arms that enter from different directions, whatever they do inside the ring. Before, no ring theorem covered net angle 0 (example 2);
- net angle >=11 with arbitrary back-running. Before (thm:ring) back-running was limited to about 1/7 of the turning. This is the cleanest improvement, and it holds without isolation, for every arc with omega<=1.4;
- any arc in |z|<=R/2 that crosses the double cone over an exit; with separated turns, any core arm that leaves this double cone by more than w;
- two disjoint isolated rings with R_{k+1}>1.15w_k, so all configurations of nested isolated rings with scale ratio above 1/260.

thm:kitearc does not need the centre on the curve and is the most reusable statement.

*Not excluded:*
- the double strand / hairpin: arms together, tip at 0, collinear with the exits up to w_k, net angle <11, next ring in |z|<=1.15w_k. Nothing bounds the number of turns wound up and unwound, so the area carried is not bounded either. This is the coil problem (O1) in nested form. The expectation that one such ring can be square-free is marked as an expectation, which is right. In a test with a hairpin about as wide as the distance of the turns there were still kites with v_0 in the hairpin and v_2 on the exit, so such an example would need strands much thinner than this distance;
- rings whose arms or exits wind at a comparable radius (0.41R to 1.42R). These include all thick packets and Fermat-type cores;
- rings that are not round up to R/300;
- arms that enter different rings in different ways with large angle outside the thin part (omega>1.4 and Theta<4piN+13).

No theorem says that a counterexample must have isolated rings. prop:few and prop:blocks give many layers per scale, not a thin ring between two radial zones. So this section closes a natural special case of (O2). It does not close (O2), and it should not be summarised as "arms cannot wind around the bad point". prop:unwind(4) is a necessary condition only; rem:sweep says so honestly. prop:thickfermat is a useful warning: it refutes the shortcut "thin ring in a dense packet = constant speed".
