module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riley Britten, Michael Kinyon, Kenneth Kunen,
   and J. D. Phillips, "Loops with universal and semi-universal flexibility", arXiv:2312.06061 (v1),
   https://arxiv.org/abs/2312.06061. Original paper copyright (c) 2023 the author(s), licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2312_06061.SteppingUp

/-!
# SUF IP Loops Are Stepping-Up and Diassociative (Section 6 and Theorem 2.3)

Formalization of Lemma 6.7 (`\label{sec:diassoc}`, lines 745--975), Corollary 6.8 (lines 977--981),
and Theorem 2.3 (`\label{thm:main2}`, lines 268--271) from *Loops with universal and
semi-universal flexibility* (`arXiv:2312.06061v1`).

## Main declarations

- `Papers.arxiv_2312_06061.suf_ip_isSteppingUp`: Lemma 6.7, proving that every SUF IP loop is a
  stepping-up loop via the 12-equation reduction `(sa:1)`--`(sa:12)`.
- `Papers.arxiv_2312_06061.suf_ip_isDiassociative`: Corollary 6.8 / `Theorem~\ref{thm:main2}`,
  concluding that every SUF IP loop is diassociative.

## Source correspondence

- `main.tex` (`\label{thm:main2}`, lines
  268--271 and 745--982).
-/

@[expose] public section

namespace Papers.arxiv_2312_06061

open Loop

section Reduction
variable {L : Type*} [Loop L]

private theorem associates_three_rev_iff (hip : HasInverseProperty L) (x y z : L) :
    Associates [x, y, z] ↔ Associates [leftInv z, leftInv y, leftInv x] := by
  rw [associates_three_iff, associates_three_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa only [hip.leftInv_mul_rev] using (congrArg leftInv h).symm
  · simpa only [hip.leftInv_mul_rev, hip.leftInv_leftInv] using (congrArg leftInv h).symm

/-- The 12 non-inverted-`bc`, non-inverted-`a` associativity conditions `(sa:1)`--`(sa:12)`
for a triple `(x, y, z)` in Lemma 6.7. -/
private def TwelveAssoc (x y z : L) : Prop :=
  Associates [x, y, y * z] ∧
  Associates [x, y * z, y] ∧
  Associates [y, y * z, x] ∧
  Associates [y * z, y, x] ∧
  Associates [y, x, y * z] ∧
  Associates [y * z, x, y] ∧
  Associates [leftInv y, y * z, x] ∧
  Associates [leftInv y, x, y * z] ∧
  Associates [y * z, x, leftInv y] ∧
  Associates [x, y * z, leftInv y] ∧
  Associates [y * z, leftInv y, x] ∧
  Associates [x, leftInv y, y * z]

/-- In an alternative, flexible IP loop `L`, if `(a, b, c)` and `(leftInv a, b, c)` both satisfy
the 12 equations `(sa:1)`--`(sa:12)`, then `StronglyAssociates a b (b * c)` holds. -/
private theorem stronglyAssociates_of_twelve (hip : HasInverseProperty L) (hflex : IsFlexible L)
    (halt : IsAlternative L) {a b c : L} (hpos : TwelveAssoc a b c)
    (hneg : TwelveAssoc (leftInv a) b c) : StronglyAssociates a b (b * c) := by
  rw [stronglyAssociates_iff_twentyFour hip hflex halt]
  have rev {u v w : L} (h : Associates [leftInv w, leftInv v, leftInv u]) :
      Associates [u, v, w] := (associates_three_rev_iff hip u v w).mpr h
  have ia : leftInv (leftInv a) = a := hip.leftInv_leftInv a
  have ib : leftInv (leftInv b) = b := hip.leftInv_leftInv b
  have ibc : leftInv (leftInv (b * c)) = b * c := hip.leftInv_leftInv (b * c)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hpos
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12⟩ := hneg
  refine ⟨⟨h1, g1, h12, ?_, g12, ?_, ?_, ?_⟩,
    ⟨h2, g2, ?_, h10, ?_, g10, ?_, ?_⟩,
    ⟨h5, h8, g5, ?_, g8, ?_, ?_, ?_⟩⟩
  · exact rev (by simpa only [ibc] using g11)
  · exact rev (by simpa only [ibc, ia] using h11)
  · exact rev (by simpa only [ibc, ib] using g4)
  · exact rev (by simpa only [ibc, ia, ib] using h4)
  · exact rev (by simpa only [ibc] using g7)
  · exact rev (by simpa only [ibc, ia] using h7)
  · exact rev (by simpa only [ibc, ib] using g3)
  · exact rev (by simpa only [ibc, ia, ib] using h3)
  · exact rev (by simpa only [ibc] using g9)
  · exact rev (by simpa only [ibc, ib] using g6)
  · exact rev (by simpa only [ibc, ia] using h9)
  · exact rev (by simpa only [ibc, ia, ib] using h6)

end Reduction

section Lemma67Helpers
variable {L : Type*} [Loop L]

private theorem ip_mul_inv_cancel_left (hip : HasInverseProperty L) (x y : L) :
    x * (leftInv x * y) = y := by
  have h := hip.1 (leftInv x) y
  rwa [hip.leftInv_leftInv] at h

private theorem ip_inv_mul_cancel_right (hip : HasInverseProperty L) (x y : L) :
    (x * leftInv y) * y = x := by
  have h := hip.2 (leftInv y) x
  rwa [← hip.leftInv_eq_rightInv, hip.leftInv_leftInv] at h

private theorem ip_mul_inv_cancel_right (hip : HasInverseProperty L) (x y : L) :
    (x * y) * leftInv y = x := by
  have h := hip.2 y x
  rwa [← hip.leftInv_eq_rightInv] at h

/-- Commutator identity `\eqref{eq:IPhflex-t1}` in loop multiplication form:
`(x * (v * y)) * (v * x) = x * (v * (y * (v * x)))`. -/
private theorem suf_ip_comm_hflex1 (hsuf : IsSUF L) (hip : HasInverseProperty L) (v x y : L) :
    (x * (v * y)) * (v * x) = x * (v * (y * (v * x))) :=
  (ipHFlex1_iff_isRightSUF_and_lip.mpr ⟨hsuf.2, hip.1⟩ v x y).symm

/-- Commutator identity `\eqref{eq:IPhflex-t2}` in loop multiplication form:
`(((x * u) * y) * u) * x = (x * u) * ((y * u) * x)`. -/
private theorem suf_ip_comm_hflex2 (hsuf : IsSUF L) (hip : HasInverseProperty L) (u x y : L) :
    (((x * u) * y) * u) * x = (x * u) * ((y * u) * x) :=
  (ipHFlex2_iff_isLeftSUF_and_rip.mpr ⟨hsuf.1, hip.2⟩ u x y).symm

/-- Left-SUF commutator identity `L(x * u⁻¹) R(u⁻¹) R(x) = R(u⁻¹) R(x) L(x * u⁻¹)` in an IP loop. -/
private theorem suf_ip_comm_lsuf (hsuf : IsSUF L) (hip : HasInverseProperty L) (u x y : L) :
    (((x * leftInv u) * y) * leftInv u) * x = (x * leftInv u) * ((y * leftInv u) * x) := by
  have hc := Equiv.congr_fun (isLeftSUF_iff_commute.mp hsuf.1 u x) y
  have hr : ∀ w : L, (Quasigroup.rightMulPerm u).symm w = w * leftInv u := fun w ↦ by
    rw [Quasigroup.rightMulPerm_symm_apply, Quasigroup.rdiv_eq_iff.mpr
      (ip_inv_mul_cancel_right hip w u)]
  have hrd : Quasigroup.rdiv x u = x * leftInv u :=
    Quasigroup.rdiv_eq_iff.mpr (ip_inv_mul_cancel_right hip x u)
  simpa only [Equiv.Perm.mul_apply, Quasigroup.leftMulPerm_apply,
    Quasigroup.rightMulPerm_apply, hr, hrd] using hc

/-- Right-SUF commutator identity `R(v⁻¹ * x) L(v⁻¹) L(x) = L(v⁻¹) L(x) R(v⁻¹ * x)`
in an IP loop. -/
private theorem suf_ip_comm_rsuf (hsuf : IsSUF L) (hip : HasInverseProperty L) (v x y : L) :
    (x * (leftInv v * y)) * (leftInv v * x) = x * (leftInv v * (y * (leftInv v * x))) := by
  have hc := Equiv.congr_fun (isRightSUF_iff_commute.mp hsuf.2 v x) y
  have hl : ∀ w : L, (Quasigroup.leftMulPerm v).symm w = leftInv v * w := fun w ↦ by
    rw [Quasigroup.leftMulPerm_symm_apply, Quasigroup.ldiv_eq_iff.mpr
      (ip_mul_inv_cancel_left hip v w)]
  have hld : Quasigroup.ldiv v x = leftInv v * x :=
    Quasigroup.ldiv_eq_iff.mpr (ip_mul_inv_cancel_left hip v x)
  simpa only [Equiv.Perm.mul_apply, Quasigroup.leftMulPerm_apply,
    Quasigroup.rightMulPerm_apply, hl, hld] using hc

/-- Equation `(sa:7)`: `A(b⁻¹, b * c, a)` from `SA(a, b, c)` and IP. -/
private theorem sa7 (hip : HasInverseProperty L) {a b c : L}
    (hsa : StronglyAssociates a b c) : Associates [leftInv b, b * c, a] := by
  rw [associates_three_iff, hip.1 b c,
    (hsa.perm12.perm23).assoc, hip.1 b (c * a)]

/-- Equation `(sa:5)`: `A(b, a, b * c)` from `SA(a, b, c)`. -/
private theorem sa5 (hsuf : IsSUF L) (hip : HasInverseProperty L) {a b c : L}
    (hsa : StronglyAssociates a b c) : Associates [b, a, b * c] := by
  rw [associates_three_iff]
  have hc := suf_ip_comm_lsuf hsuf hip c (b * c) (a * c)
  rw [ip_mul_inv_cancel_right hip b c, ip_mul_inv_cancel_right hip a c,
    ← (hsa.perm12).assoc, ip_mul_inv_cancel_right hip (b * a) c] at hc
  exact hc

/-- Equation `(sa:8)`: `A(b⁻¹, a, b * c)` from `SA(a, b, c)`. -/
private theorem sa8 (hsuf : IsSUF L) (hip : HasInverseProperty L) {a b c : L}
    (hsa : StronglyAssociates a b c) : Associates [leftInv b, a, b * c] := by
  rw [associates_three_iff]
  have hc := suf_ip_comm_lsuf hsuf hip c (b * c) ((leftInv b * a) * c)
  have hbac : b * ((leftInv b * a) * c) = a * c := by
    rw [((hsa.inv_mid hip).perm12).assoc, ip_mul_inv_cancel_left hip b (a * c)]
  rw [ip_mul_inv_cancel_right hip b c, hbac, ip_mul_inv_cancel_right hip a c,
    ip_mul_inv_cancel_right hip (leftInv b * a) c] at hc
  have hl := congrArg (leftInv b * ·) hc
  rw [hip.1 b ((leftInv b * a) * (b * c))] at hl
  exact hl.symm

/-- Equation `(sa:6)`: `A(b * c, a, b)` from `SA(a, b, c)` and `(sa:8)`. -/
private theorem sa6 (hsuf : IsSUF L) (hip : HasInverseProperty L) {a b c : L}
    (hsa : StronglyAssociates a b c) : Associates [b * c, a, b] := by
  rw [associates_three_iff]
  have ha8 := sa8 hsuf hip ((((hsa.perm23).inv_left hip).inv_mid hip).inv_right hip)
  rw [associates_three_iff, hip.leftInv_leftInv, ← hip.leftInv_mul_rev b c] at ha8
  have ha_rev := (associates_three_rev_iff hip (b * c) a (leftInv c)).mpr
    (by simpa only [hip.leftInv_leftInv] using (associates_three_iff _ _ _).mpr ha8)
  rw [associates_three_iff] at ha_rev
  have hc := suf_ip_comm_lsuf hsuf hip (leftInv c) b (a * leftInv c)
  rw [hip.leftInv_leftInv, ip_inv_mul_cancel_right hip a c, ← ha_rev,
    ip_inv_mul_cancel_right hip ((b * c) * a) c] at hc
  exact hc

/-- Equation `(sa:4)`: `A(b * c, b, a)` from `SA(a, b, c)`, `(sa:8)`, and `(sa:6)`. -/
private theorem sa4 (hsuf : IsSUF L) (hip : HasInverseProperty L) {a b c : L}
    (hsa : StronglyAssociates a b c) : Associates [b * c, b, a] := by
  rw [associates_three_iff]
  have h1 : ((b * c) * leftInv a) * (b * a) = b * ((c * leftInv a) * (b * a)) := by
    have hc := suf_ip_comm_lsuf hsuf hip a (b * a) c
    rwa [ip_mul_inv_cancel_right hip b a] at hc
  have h2 : (c * leftInv a) * (b * a) = ((c * leftInv a) * b) * a := by
    have ha8 := sa8 hsuf hip (((hsa.perm12).inv_left hip).inv_right hip)
    have hca : leftInv (c * leftInv a) = a * leftInv c := by
      rw [hip.leftInv_mul_rev, hip.leftInv_leftInv]
    rw [associates_three_iff, ← hca] at ha8
    have hr := (associates_three_rev_iff hip (c * leftInv a) b a).mpr
      ((associates_three_iff _ _ _).mpr ha8)
    exact ((associates_three_iff _ _ _).mp hr).symm
  have h3 : b * (((c * leftInv a) * b) * a) = ((b * c) * (leftInv a * b)) * a := by
    have hc := suf_ip_comm_hflex2 hsuf hip (leftInv a * b) a c
    rw [ip_mul_inv_cancel_left hip a b,
      ← (((hsa.perm13).perm23).inv_mid hip).assoc] at hc
    exact hc.symm
  have h4 : ((b * c) * (leftInv a * b)) * a = (((b * c) * leftInv a) * b) * a := by
    have ha6 := sa6 hsuf hip (hsa.inv_left hip)
    rw [associates_three_iff] at ha6
    rw [ha6]
  have hfour : ((b * c) * leftInv a) * (b * a) = (((b * c) * leftInv a) * b) * a :=
    h1.trans ((congrArg (b * ·) h2).trans (h3.trans h4))
  have hinv_bca : leftInv ((b * c) * leftInv a) * (b * c) = a := by
    rw [hip.leftInv_mul_rev, hip.leftInv_leftInv, ip_inv_mul_cancel_right hip a (b * c)]
  have hc := suf_ip_comm_rsuf hsuf hip ((b * c) * leftInv a) (b * c)
    (((b * c) * leftInv a) * b)
  rw [hinv_bca, hip.1 ((b * c) * leftInv a) b, ← hfour,
    hip.1 ((b * c) * leftInv a) (b * a)] at hc
  exact hc

/-- Equation `(sa:2)`: `A(a, b * c, b)` from `SA(a, b, c)`, `(sa:5)`, and `(sa:4)`. -/
private theorem sa2 (hsuf : IsSUF L) (hip : HasInverseProperty L) {a b c : L}
    (hsa : StronglyAssociates a b c) : Associates [a, b * c, b] := by
  rw [associates_three_iff]
  have h1 : (a * (b * c)) * b = (a * b) * (c * b) := by
    have ha5 := sa5 hsuf hip ((((hsa.perm13).inv_left hip).inv_mid hip).inv_right hip)
    rw [associates_three_iff, ← hip.leftInv_mul_rev a b] at ha5
    have hr := (associates_three_rev_iff hip (a * b) c b).mpr
      ((associates_three_iff _ _ _).mpr ha5)
    rw [associates_three_iff, hsa.assoc] at hr
    exact hr
  have h2 : (a * b) * (c * b) = a * ((b * c) * b) := by
    have ha4 := sa4 hsuf hip (((hsa.inv_left hip).inv_mid hip).inv_right hip)
    rw [associates_three_iff, ← hip.leftInv_mul_rev c b] at ha4
    have hr := (associates_three_rev_iff hip a b (c * b)).mpr
      ((associates_three_iff _ _ _).mpr ha4)
    rw [associates_three_iff, ← hsuf.isFlexible b c] at hr
    exact hr
  exact h1.trans h2

/-- Equation `(sa:3)`: `A(b, b * c, a)` from `SA(a, b, c)`, `(sa:6)`, `(sa:2)`, and `(sa:4)`. -/
private theorem sa3 (hsuf : IsSUF L) (hip : HasInverseProperty L) {a b c : L}
    (hsa : StronglyAssociates a b c) : Associates [b, b * c, a] := by
  rw [associates_three_iff]
  have hbacb : b * ((leftInv a * c) * b) = (b * leftInv a) * (c * b) := by
    have ha6 := sa6 hsuf hip ((hsa.inv_mid hip).inv_right hip)
    have hcb : leftInv (c * b) = leftInv b * leftInv c := hip.leftInv_mul_rev c b
    rw [associates_three_iff, ← hcb] at ha6
    have hr := (associates_three_rev_iff hip b (leftInv a) (c * b)).mpr
      (by simpa only [hip.leftInv_leftInv] using (associates_three_iff _ _ _).mpr ha6)
    rw [associates_three_iff, ← ((hsa.inv_left hip).perm23).assoc] at hr
    exact hr.symm
  have hstep1 : (a * leftInv b) * (b * (leftInv a * ((b * c) * b))) = (b * c) * b := by
    have hc := suf_ip_comm_lsuf hsuf hip (c * b) ((b * c) * b) ((leftInv a * c) * b)
    have h1 : ((b * c) * b) * leftInv (c * b) = b := by
      rw [hsuf.isFlexible b c, ip_mul_inv_cancel_right hip b (c * b)]
    have h2 : ((leftInv a * c) * b) * leftInv (c * b) = leftInv a := by
      rw [((hsa.inv_left hip).perm23).assoc, ip_mul_inv_cancel_right hip (leftInv a) (c * b)]
    rw [h1, hbacb, ip_mul_inv_cancel_right hip (b * leftInv a) (c * b), h2] at hc
    have hl := congrArg ((a * leftInv b) * ·) hc
    have hinv : leftInv (b * leftInv a) = a * leftInv b := by
      rw [hip.leftInv_mul_rev, hip.leftInv_leftInv]
    conv_lhs at hl => rw [← hinv, hip.1 (b * leftInv a) ((b * c) * b)]
    exact hl.symm
  have ha_bcb : leftInv a * ((b * c) * b) = ((leftInv a * b) * c) * b := by
    have ha2 := sa2 hsuf hip (hsa.inv_left hip)
    rw [associates_three_iff, ← (hsa.inv_left hip).assoc] at ha2
    exact ha2.symm
  have hstep2 : (a * leftInv b) * (((b * (leftInv a * b)) * c) * a) = (b * c) * a := by
    have hc := suf_ip_comm_hflex2 hsuf hip (leftInv b) a ((b * ((leftInv a * b) * c)) * b)
    have hf : (b * ((leftInv a * b) * c)) * b = b * (((leftInv a * b) * c) * b) :=
      hsuf.isFlexible b ((leftInv a * b) * c)
    rw [hf, ← ha_bcb, hstep1, ip_mul_inv_cancel_right hip (b * c) b,
      ha_bcb, ← hf, ip_mul_inv_cancel_right hip (b * ((leftInv a * b) * c)) b] at hc
    have ha_bab : b * ((leftInv a * b) * c) = (b * (leftInv a * b)) * c := by
      have ha2 := sa2 hsuf hip (((hsa.perm13).inv_left hip).inv_mid hip)
      have hab : leftInv (leftInv a * b) = leftInv b * a := by
        rw [hip.leftInv_mul_rev, hip.leftInv_leftInv]
      rw [associates_three_iff, ← hab] at ha2
      have hr := (associates_three_rev_iff hip b (leftInv a * b) c).mpr
        ((associates_three_iff _ _ _).mpr ha2)
      exact ((associates_three_iff _ _ _).mp hr).symm
    rw [ha_bab] at hc
    exact hc.symm
  have hbab_c : (b * (leftInv a * b)) * c = (b * leftInv a) * (b * c) := by
    have ha4 := sa4 hsuf hip ((hsa.perm13).inv_right hip)
    rw [associates_three_iff, hsuf.isFlexible b (leftInv a)] at ha4
    exact ha4
  have hc := suf_ip_comm_hflex1 hsuf hip (a * leftInv b) b ((b * (leftInv a * b)) * c)
  have hinv : leftInv (a * leftInv b) = b * leftInv a := by
    rw [hip.leftInv_mul_rev, hip.leftInv_leftInv]
  rw [ip_inv_mul_cancel_right hip a b, hstep2, hbab_c, ← hinv,
    ip_mul_inv_cancel_left hip (a * leftInv b) (b * c)] at hc
  exact hc

/-- Equation `(sa:11)`: `A(b * c, b⁻¹, a)` from `SA(a, b, c)` and `(sa:2)`. -/
private theorem sa11 (hsuf : IsSUF L) (hip : HasInverseProperty L) {a b c : L}
    (hsa : StronglyAssociates a b c) : Associates [b * c, leftInv b, a] := by
  rw [associates_three_iff]
  have h1a : a * (leftInv b * ((leftInv c * leftInv b) * a)) =
      a * ((leftInv b * (leftInv c * leftInv b)) * a) := by
    have ha2 := sa2 hsuf hip (hsa.inv_left hip)
    have hr := (associates_three_rev_iff hip (leftInv b) (leftInv c * leftInv b) a).mpr
      (by simpa only [hip.leftInv_leftInv, hip.leftInv_mul_rev] using ha2)
    rw [associates_three_iff] at hr
    rw [hr]
  have h1b : a * ((leftInv b * (leftInv c * leftInv b)) * a) =
      ((a * (leftInv b * leftInv c)) * leftInv b) * a := by
    have ha2 := sa2 hsuf hip ((hsa.inv_mid hip).inv_right hip)
    rw [associates_three_iff] at ha2
    rw [← hsuf.isFlexible (leftInv b) (leftInv c), ha2,
      hsuf.isFlexible a ((leftInv b * leftInv c) * leftInv b)]
  have h1c : ((a * (leftInv b * leftInv c)) * leftInv b) * a =
      (a * leftInv b) * ((leftInv c * leftInv b) * a) := by
    have hc := suf_ip_comm_hflex2 hsuf hip (leftInv b) a (leftInv c)
    rwa [((hsa.inv_mid hip).inv_right hip).assoc] at hc
  have hstep1 : a * (leftInv b * ((leftInv c * leftInv b) * a)) =
      (a * leftInv b) * ((leftInv c * leftInv b) * a) := h1a.trans (h1b.trans h1c)
  have hinv_w : leftInv ((leftInv c * leftInv b) * a) = leftInv a * (b * c) := by
    rw [hip.leftInv_mul_rev, hip.leftInv_mul_rev, hip.leftInv_leftInv, hip.leftInv_leftInv]
  have hstep2 : ((b * c) * (leftInv b * ((leftInv c * leftInv b) * a))) *
      (leftInv a * (b * c)) = (b * c) * leftInv b := by
    have hc := suf_ip_comm_rsuf hsuf hip a (b * c)
      (a * (leftInv b * ((leftInv c * leftInv b) * a)))
    rw [hip.1 a _, hstep1, ← hinv_w,
      ip_mul_inv_cancel_right hip (a * leftInv b) ((leftInv c * leftInv b) * a),
      hip.1 a (leftInv b)] at hc
    rwa [hinv_w] at hc
  have hc := suf_ip_comm_lsuf hsuf hip ((leftInv c * leftInv b) * a) a
    (leftInv b * ((leftInv c * leftInv b) * a))
  rw [hinv_w, ip_mul_inv_cancel_left hip a (b * c), hstep2, ← hinv_w,
    ip_mul_inv_cancel_right hip (leftInv b) ((leftInv c * leftInv b) * a)] at hc
  exact hc

/-- Equation `(sa:10)`: `A(a, b * c, b⁻¹)` from `SA(a, b, c)`, `(sa:8)`, and `(sa:11)`. -/
private theorem sa10 (hsuf : IsSUF L) (hip : HasInverseProperty L) {a b c : L}
    (hsa : StronglyAssociates a b c) : Associates [a, b * c, leftInv b] := by
  rw [associates_three_iff]
  have h1 : (a * (b * c)) * leftInv b = (a * b) * (c * leftInv b) := by
    have ha8 := sa8 hsuf hip ((((hsa.perm13).inv_left hip).inv_mid hip).inv_right hip)
    rw [associates_three_iff, hip.leftInv_leftInv, ← hip.leftInv_mul_rev a b] at ha8
    have hr := (associates_three_rev_iff hip (a * b) c (leftInv b)).mpr
      (by simpa only [hip.leftInv_leftInv] using (associates_three_iff _ _ _).mpr ha8)
    rw [associates_three_iff, hsa.assoc] at hr
    exact hr
  have h2 : (a * b) * (c * leftInv b) = a * ((b * c) * leftInv b) := by
    have ha11 := sa11 hsuf hip ((hsa.inv_left hip).inv_right hip)
    have hcb : leftInv (c * leftInv b) = b * leftInv c := by
      rw [hip.leftInv_mul_rev, hip.leftInv_leftInv]
    rw [associates_three_iff, ← hcb] at ha11
    have hr := (associates_three_rev_iff hip a b (c * leftInv b)).mpr
      ((associates_three_iff _ _ _).mpr ha11)
    have hbc_ib : (b * c) * leftInv b = b * (c * leftInv b) :=
      hsa b c (leftInv b) (.inl (by simp)) (.inl (by simp)) (.inr ⟨b, by simp, rfl⟩)
    rw [associates_three_iff, ← hbc_ib] at hr
    exact hr
  exact h1.trans h2

/-- Equation `(sa:9)`: `A(b * c, a, b⁻¹)` from `SA(a, b, c)` and `(sa:10)`. -/
private theorem sa9 (hsuf : IsSUF L) (hip : HasInverseProperty L) {a b c : L}
    (hsa : StronglyAssociates a b c) : Associates [b * c, a, leftInv b] := by
  rw [associates_three_iff]
  have hba_c : (b * (a * leftInv b)) * leftInv c = b * ((a * leftInv b) * leftInv c) := by
    have ha10 := sa10 hsuf hip ((hsa.perm13).inv_right hip)
    have hab : leftInv (a * leftInv b) = b * leftInv a := by
      rw [hip.leftInv_mul_rev, hip.leftInv_leftInv]
    rw [associates_three_iff, ← hab] at ha10
    have hr := (associates_three_rev_iff hip b (a * leftInv b) (leftInv c)).mpr
      (by simpa only [hip.leftInv_leftInv] using (associates_three_iff _ _ _).mpr ha10)
    exact (associates_three_iff _ _ _).mp hr
  have hstep1 : ((b * c) * ((a * leftInv b) * leftInv c)) * c = ((b * c) * a) * leftInv b := by
    have hc := suf_ip_comm_lsuf hsuf hip (leftInv c) b ((a * leftInv b) * leftInv c)
    rw [hip.leftInv_leftInv, ip_inv_mul_cancel_right hip (a * leftInv b) c,
      ip_inv_mul_cancel_right hip a b] at hc
    have hr := congrArg (· * leftInv b) hc
    rwa [ip_mul_inv_cancel_right hip _ b] at hr
  have hc := suf_ip_comm_rsuf hsuf hip b (b * c) (b * ((a * leftInv b) * leftInv c))
  rw [hip.1 b c, hip.1 b ((a * leftInv b) * leftInv c), hstep1, ← hba_c,
    ip_inv_mul_cancel_right hip (b * (a * leftInv b)) c,
    hip.1 b (a * leftInv b)] at hc
  exact hc

/-- Equation `(sa:12)`: `A(a, b⁻¹, b * c)` from `SA(a, b, c)`, `(sa:8)`, `(sa:9)`, and `(sa:5)`. -/
private theorem sa12 (hsuf : IsSUF L) (hip : HasInverseProperty L) {a b c : L}
    (hsa : StronglyAssociates a b c) : Associates [a, leftInv b, b * c] := by
  rw [associates_three_iff]
  have hca_b : (c * a) * leftInv b = c * (a * leftInv b) :=
    (((hsa.perm13).perm23).inv_right hip).assoc
  have h1 : (leftInv c * b) * ((c * a) * leftInv b) = (leftInv c * ((b * c) * a)) * leftInv b := by
    have ha8 := sa8 hsuf hip ((hsa.perm12).perm23)
    rw [associates_three_iff, ← ((hsa.perm12).perm23).assoc] at ha8
    have hc := suf_ip_comm_hflex1 hsuf hip c (leftInv c * b) (a * leftInv b)
    rw [ip_mul_inv_cancel_left hip c b, ← hca_b,
      ip_inv_mul_cancel_right hip a b, ha8] at hc
    have hr := congrArg (· * leftInv b) hc
    rwa [ip_mul_inv_cancel_right hip _ b] at hr
  have hbc_ab : (b * c) * (a * leftInv b) = b * ((c * a) * leftInv b) := by
    have ha9 := sa9 hsuf hip (((hsa.perm13).inv_left hip).inv_right hip)
    have hab : leftInv (a * leftInv b) = b * leftInv a := by
      rw [hip.leftInv_mul_rev, hip.leftInv_leftInv]
    rw [associates_three_iff, ← hab] at ha9
    have hr := (associates_three_rev_iff hip b c (a * leftInv b)).mpr
      ((associates_three_iff _ _ _).mpr ha9)
    rw [associates_three_iff, ← hca_b] at hr
    exact hr
  have h2 : (leftInv c * ((b * c) * a)) * leftInv b = leftInv c * (b * ((c * a) * leftInv b)) := by
    have hc := suf_ip_comm_hflex1 hsuf hip (b * c) (leftInv c) (a * leftInv b)
    rw [ip_mul_inv_cancel_right hip b c, hbc_ab,
      ip_inv_mul_cancel_right hip a b] at hc
    have hr := congrArg (· * leftInv b) hc
    rw [ip_mul_inv_cancel_right hip _ b] at hr
    exact hr.symm
  have hstep1 : (leftInv c * b) * ((c * a) * leftInv b) =
      leftInv c * (b * ((c * a) * leftInv b)) := h1.trans h2
  have hmid : (a * leftInv b) * (b * ((c * a) * leftInv b)) = a * ((c * a) * leftInv b) := by
    have hc := suf_ip_comm_hflex1 hsuf hip c (a * leftInv b) (leftInv c * b)
    rw [← hca_b, ip_mul_inv_cancel_left hip c b,
      ip_inv_mul_cancel_right hip a b, hstep1, ip_mul_inv_cancel_left hip c _] at hc
    exact hc.symm
  have hend : a * ((c * a) * leftInv b) = (a * c) * (a * leftInv b) := by
    have ha5 := sa5 hsuf hip (((hsa.perm13).perm23).inv_right hip)
    rw [associates_three_iff, ← hca_b] at ha5
    exact ha5.symm
  have htot : ((a * leftInv b) * (b * c)) * (a * leftInv b) = (a * c) * (a * leftInv b) := by
    rw [hsuf.isFlexible (a * leftInv b) (b * c), hbc_ab, hmid, hend]
  exact (Quasigroup.mul_right_cancel htot).trans (congrArg (a * ·) (hip.1 b c).symm)

/-- Equation `(sa:1)`: `A(a, b, b * c)` from `SA(a, b, c)`, `(sa:2)`, and `(sa:12)`. -/
private theorem sa1 (hsuf : IsSUF L) (hip : HasInverseProperty L) {a b c : L}
    (hsa : StronglyAssociates a b c) : Associates [a, b, b * c] := by
  rw [associates_three_iff]
  have h1a : ((a * leftInv c) * a) * leftInv b = a * ((leftInv c * a) * leftInv b) := by
    have ha2 := sa2 hsuf hip ((hsa.perm12).inv_mid hip)
    have hca : leftInv (leftInv c * a) = leftInv a * c := by
      rw [hip.leftInv_mul_rev, hip.leftInv_leftInv]
    rw [associates_three_iff, ← hca] at ha2
    have hr := (associates_three_rev_iff hip a (leftInv c * a) (leftInv b)).mpr
      (by simpa only [hip.leftInv_leftInv] using (associates_three_iff _ _ _).mpr ha2)
    rw [associates_three_iff, ← hsuf.isFlexible a (leftInv c)] at hr
    exact hr
  have h1b : (leftInv c * leftInv b) * (b * a) = leftInv c * a := by
    have ha12 := sa12 hsuf hip ((hsa.perm13).inv_left hip)
    rw [associates_three_iff, hip.1 b a] at ha12
    exact ha12
  have h1c : a * ((leftInv c * a) * leftInv b) =
      (((a * leftInv c) * leftInv b) * (b * a)) * leftInv b := by
    have hc := suf_ip_comm_hflex2 hsuf hip (b * a) (leftInv b) (leftInv c * leftInv b)
    rw [hip.1 b a, h1b, ← (((hsa.perm23).inv_mid hip).inv_right hip).assoc] at hc
    exact hc.symm
  have hinv_ac : leftInv ((a * leftInv c) * leftInv b) = (b * c) * leftInv a := by
    rw [hip.leftInv_mul_rev, hip.leftInv_mul_rev, hip.leftInv_leftInv, hip.leftInv_leftInv,
      ← (((hsa.perm12).perm23).inv_right hip).assoc]
  have hstep1 : ((b * c) * leftInv a) * ((a * leftInv c) * a) = b * a := by
    have hq := Quasigroup.mul_right_cancel (x := leftInv b) (h1a.trans h1c)
    have hl := congrArg (((b * c) * leftInv a) * ·) hq
    conv_rhs at hl => rw [← hinv_ac, hip.1 ((a * leftInv c) * leftInv b) (b * a)]
    exact hl
  have hstep2 : ((b * c) * leftInv a) * ((a * leftInv c) * (b * c)) = b * (b * c) := by
    have hc := suf_ip_comm_lsuf hsuf hip a (b * c) ((a * leftInv c) * a)
    rw [ip_mul_inv_cancel_right hip (a * leftInv c) a, hstep1,
      ip_mul_inv_cancel_right hip b a] at hc
    exact hc.symm
  have hbc_ac : leftInv ((a * leftInv c) * leftInv b) * (a * leftInv c) = b := by
    rw [hip.leftInv_mul_rev, hip.leftInv_leftInv, ip_inv_mul_cancel_right hip b (a * leftInv c)]
  have hc := suf_ip_comm_hflex1 hsuf hip ((b * c) * leftInv a) a (a * leftInv c)
  rw [ip_inv_mul_cancel_right hip (b * c) a, hstep2, ← hinv_ac, hbc_ac] at hc
  exact hc

end Lemma67Helpers

/-! ### Lemma 6.7 and Corollary 6.8 / Theorem 2.3 -/

/-- Lemma 6.7 (`\label{sec:diassoc}`, lines 745--975): every SUF IP loop is a stepping-up loop. -/
theorem suf_ip_isSteppingUp {L : Type*} [Loop L] (hsuf : IsSUF L)
    (hip : HasInverseProperty L) : IsSteppingUp L := by
  have hflex : IsFlexible L := hsuf.isFlexible
  have halt : IsAlternative L := suf_ip_isAlternative hsuf hip
  have htwelve : ∀ x y z : L, StronglyAssociates x y z → TwelveAssoc x y z := fun x y z hsa ↦
    ⟨sa1 hsuf hip hsa, sa2 hsuf hip hsa, sa3 hsuf hip hsa, sa4 hsuf hip hsa,
     sa5 hsuf hip hsa, sa6 hsuf hip hsa, sa7 hip hsa, sa8 hsuf hip hsa,
     sa9 hsuf hip hsa, sa10 hsuf hip hsa, sa11 hsuf hip hsa, sa12 hsuf hip hsa⟩
  exact ⟨hip, halt, hflex, fun a b c hsa ↦
    stronglyAssociates_of_twelve hip hflex halt (htwelve a b c hsa)
      (htwelve (leftInv a) b c (hsa.inv_left hip))⟩

/-- Corollary 6.8 and `Theorem~\ref{thm:main2}` (lines 268--271 and 977--981): every SUF IP loop
is diassociative. -/
theorem suf_ip_isDiassociative {L : Type*} [Loop L] (hsuf : IsSUF L)
    (hip : HasInverseProperty L) : IsDiassociative L :=
  (suf_ip_isSteppingUp hsuf hip).isDiassociative

end Papers.arxiv_2312_06061
