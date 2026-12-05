module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Bonatto, "Two Galois connections for
   left quasigroups", arXiv:2311.14574, https://arxiv.org/abs/2311.14574. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_14574.GaloisConnections
public import Papers.arxiv_2311_14574.Commutator
public import Mathlib.Data.Finsupp.Basic

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# Examples, Counterexamples, and Refutations for Displacement Operators

Formalization of `Example \ref{example 8,1}` (`SmallQuandle(8, 1)`), together with
standard-Lean-axioms refutations for the literal $\mathrm{Dis}^\alpha$ definition, Lemma
`\ref{CDSg for affine}`, and the affine superconnectedness remark of Marco Bonatto's
*Two Galois connections for left quasigroups* (`arXiv:2311.14574`,
`Galois_3.tex:221, 804-806, 1270-1272, 1287, 1332`), and non-vacuity witnesses.

## Main declarations

- `AffZ2Shift`, `AffZ2Shift.nontrivial`, `AffZ2Shift.isSimple`, `AffZ2Shift.dis_eq_bot`,
  `AffZ2Shift.disUpperLiteral_top_eq_top`, `AffZ2Shift.not_disUpperLiteral_le_dis`,
  `refuted_disUpperLiteral_le_dis`: counterexample refuting
  $\mathrm{Dis}^\alpha \le \mathrm{Dis}(Q)$ for the literal subgroup in `Galois_3.tex:221`.
- `AffineLQ.isAbelianLQ`: abelianness of every affine left quasigroup.
- `omega4`, `Tet4`, `tetCocycle`, `SmallQuandle8_1`, `SmallQuandle8_1.isQuandle`,
  `SmallQuandle8_1.isConnectedBy_dis`, `SmallQuandle8_1.isConnected`,
  `SmallQuandle8_1.isNilpotentOfLength_two`, `SmallQuandle8_1.con_eq_bot_or_ker_or_top`,
  `SmallQuandle8_1.admissible_eq_bot_or_disUpper_or_top`, `SmallQuandle8_1.hasCDOs`,
  `SmallQuandle8_1.not_isSharp`, `SmallQuandle8_1.not_hasCDSg`, `refuted_cdsg_for_affine`:
  structural classification of `SmallQuandle(8, 1)` (`Galois_3.tex:804-806, 1332`) and disproof
  of literal `Lemma \ref{CDSg for affine}` (`Galois_3.tex:1270-1272`).
- `pruferShift`, `pruferAut`, `oneSubEnd_pruferAut`, `PruferAffine`, `PruferAffine.isQuandle`,
  `PruferAffine.hasCDOs`, `PruferAffine.not_isSuperconnected`,
  `refuted_affine_cdos_imp_superconnected`: affine quandle over
  $\bigoplus_{\mathbb{N}} \mathbb{Z}_2$ with CDOs that is not superconnected, refuting
  `Galois_3.tex:1287`.
- `nonvacuity_counterexamples`: joint non-vacuity witness confirming all standing hypotheses hold
  on `AffZ2Shift`, `SmallQuandle8_1`, and `PruferAffine`.

## Source correspondence

- `Galois_3.tex:221`: `AffZ2Shift`, `refuted_disUpperLiteral_le_dis`.
- `Galois_3.tex:804-806, 1332`: `Tet4`, `SmallQuandle8_1`,
  `SmallQuandle8_1.isQuandle`, `SmallQuandle8_1.isNilpotentOfLength_two`,
  `SmallQuandle8_1.hasCDOs`, `SmallQuandle8_1.not_hasCDSg`.
- `Galois_3.tex:1270-1272`: `refuted_cdsg_for_affine`.
- `Galois_3.tex:1287`: `PruferAffine`, `PruferAffine.hasCDOs`, `PruferAffine.not_isSuperconnected`,
  `refuted_affine_cdos_imp_superconnected`.

## Formalization Notes

- `Galois_3.tex:221` defines $\mathrm{Dis}^\alpha$ as a subgroup of $\mathrm{LMlt}(Q)$ rather
  than $\mathrm{Dis}(Q)$, falsified for $\alpha = 1_Q$ on `AffZ2Shift`
  (`refuted_disUpperLiteral_le_dis`).
- `Galois_3.tex:1270-1272` claims CDOs on an idempotent central
  extension $\mathrm{Aff}(Q, A, 1 - f, f, \theta)$ imply superconnectedness of
  $\mathrm{Aff}(A, 1 - f, f, 0)$, refuted by `SmallQuandle8_1` (`refuted_cdsg_for_affine`).
- `Galois_3.tex:1287` claims affine quandles with CDOs are superconnected, refuted by
  `PruferAffine` (`refuted_affine_cdos_imp_superconnected`).
-/

public section

namespace Papers.arxiv_2311_14574

open FirstOrder FirstOrder.Language AffineLQ

/-! ### Counterexample to Literal `disUpperLiteral ≤ dis` (`Galois_3.tex:221`) -/

section LiteralDisUpperCounterexample

/-- Two-element cyclic shift left quasigroup $\mathrm{Aff}(\mathbb{Z}_2, 0, \mathrm{id}, 1)$ with
`x * y = y + 1`, separating `disUpperLiteral` from `dis` (`Galois_3.tex:221`). -/
abbrev AffZ2Shift : Type :=
  AffineLQ (ZMod 2) 0 (AddEquiv.refl (ZMod 2)) 1

namespace AffZ2Shift

/-- `AffZ2Shift` has at least two distinct elements. -/
theorem nontrivial : Nontrivial AffZ2Shift :=
  ⟨⟨⟨0⟩, ⟨1⟩, fun h ↦ absurd (congrArg AffineLQ.val h) (by decide)⟩⟩

/-- `AffZ2Shift` is simple. -/
theorem isSimple : IsSimple AffZ2Shift := by
  refine ⟨nontrivial, fun α ↦ ?_⟩
  by_cases h : α ⟨0⟩ ⟨1⟩
  · right
    ext ⟨x⟩ ⟨y⟩
    fin_cases x <;> fin_cases y <;> simp only [Congruence.top_rel, iff_true]
    · exact α.refl _
    · exact h
    · exact α.symm h
    · exact α.refl _
  · left
    ext ⟨x⟩ ⟨y⟩
    fin_cases x <;> fin_cases y <;> simp only [Congruence.bot_rel]
    · exact ⟨fun _ ↦ trivial, fun _ ↦ α.refl _⟩
    · exact ⟨fun h01 ↦ (h h01).elim, fun h01 ↦ by cases h01⟩
    · exact ⟨fun h10 ↦ (h (α.symm h10)).elim, fun h10 ↦ by cases h10⟩
    · exact ⟨fun _ ↦ trivial, fun _ ↦ α.refl _⟩

/-- The displacement group of `AffZ2Shift` is trivial because every left multiplication equals the
shift `y ↦ y + 1`. -/
theorem dis_eq_bot : dis AffZ2Shift = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro g hg
  rw [dis_def, disRel_def] at hg
  induction hg using Subgroup.closure_induction with
  | mem _ hm =>
    rcases hm with ⟨k, x, y, _, rfl⟩
    have hxy : leftMulGen x = leftMulGen y := by
      ext ⟨z⟩
      simp [AffineLQ.val_mul]
    rw [hxy]
    simp
  | one => rfl
  | mul _ _ _ _ iha ihb => rw [iha, ihb, mul_one]
  | inv _ _ iha => rw [iha, inv_one]

/-- The literal upper displacement subgroup `disUpperLiteral (⊤ : Con AffZ2Shift).toSetoid`
equals all of `lmlt AffZ2Shift`. -/
theorem disUpperLiteral_top_eq_top :
    disUpperLiteral (⊤ : Con AffZ2Shift).toSetoid = ⊤ := by
  ext g
  simp [mem_disUpperLiteral_iff]

/-- `disUpperLiteral ⊤` is not contained in `dis AffZ2Shift`, since `L_0 ∈ disUpperLiteral ⊤` is
nontrivial while `dis AffZ2Shift = ⊥`. -/
theorem not_disUpperLiteral_le_dis :
    ¬ (disUpperLiteral (⊤ : Con AffZ2Shift).toSetoid ≤ dis AffZ2Shift) := by
  intro hle
  rw [disUpperLiteral_top_eq_top, dis_eq_bot] at hle
  have hmem : leftMulGen (⟨0⟩ : AffZ2Shift) ∈ (⊥ : Subgroup (lmlt AffZ2Shift)) := hle trivial
  rw [Subgroup.mem_bot] at hmem
  have h0 := congrArg (fun g : lmlt AffZ2Shift ↦ (g.1 ⟨0⟩).val) hmem
  change ((⟨0⟩ : AffZ2Shift) * ⟨0⟩).val = (0 : ZMod 2) at h0
  simp only [AffineLQ.val_mul, AddEquiv.refl_apply] at h0
  exact absurd h0 (by decide)

end AffZ2Shift

/-- Refutation of the literal definition of $\mathrm{Dis}^\alpha$ as a subgroup of
$\mathrm{LMlt}(Q)$ in `Galois_3.tex:221`: `disUpperLiteral ⊤` can fail to lie in `dis Q`. -/
theorem refuted_disUpperLiteral_le_dis :
    ¬ ∀ (Q : Type) [LeftQuasigroup Q] (α : Con Q), disUpperLiteral α.toSetoid ≤ dis Q :=
  fun h ↦ AffZ2Shift.not_disUpperLiteral_le_dis (h AffZ2Shift ⊤)

end LiteralDisUpperCounterexample

/-! ### General Rack Conjugation and Abelianness of Affine Left Quasigroups -/

section RackAndAffineHelpers

private lemma rack_conj_leftMulGen {Q : Type*} [LeftQuasigroup Q] (hr : IsRack Q)
    (u x : Q) : leftMulGen u * leftMulGen x * (leftMulGen u)⁻¹ = leftMulGen (u * x) := by
  ext z
  change (leftMulGen u).1 ((leftMulGen x).1 (((leftMulGen u)⁻¹).1 z)) = (leftMulGen (u * x)).1 z
  rw [leftMulGen_inv_apply, leftMulGen_apply, leftMulGen_apply, leftMulGen_apply]
  have h := hr u x (LeftQuasigroup.ldiv u z)
  rwa [LeftQuasigroup.mul_ldiv_cancel] at h

private lemma rack_inv_conj_leftMulGen {Q : Type*} [LeftQuasigroup Q] (hr : IsRack Q)
    (u x : Q) :
    (leftMulGen u)⁻¹ * leftMulGen x * leftMulGen u = leftMulGen (LeftQuasigroup.ldiv u x) := by
  ext z
  change ((leftMulGen u)⁻¹).1 ((leftMulGen x).1 ((leftMulGen u).1 z)) =
    (leftMulGen (LeftQuasigroup.ldiv u x)).1 z
  rw [leftMulGen_inv_apply, leftMulGen_apply, leftMulGen_apply, leftMulGen_apply]
  apply (LeftQuasigroup.leftMulPerm u).injective
  simp only [LeftQuasigroup.leftMulPerm_apply, LeftQuasigroup.mul_ldiv_cancel]
  rw [hr u (LeftQuasigroup.ldiv u x) z, LeftQuasigroup.mul_ldiv_cancel]

private lemma rack_conj_leftMulGen_mul_inv {Q : Type*} [LeftQuasigroup Q] (hr : IsRack Q)
    (k : lmlt Q) (x y : Q) :
    ∃ x' y' : Q,
      k * (leftMulGen x * (leftMulGen y)⁻¹) * k⁻¹ = leftMulGen x' * (leftMulGen y')⁻¹ := by
  have hpair : ∀ (k : lmlt Q) (x y : Q),
      (∃ x' y' : Q,
        k * (leftMulGen x * (leftMulGen y)⁻¹) * k⁻¹ = leftMulGen x' * (leftMulGen y')⁻¹) ∧
      (∃ x' y' : Q,
        k⁻¹ * (leftMulGen x * (leftMulGen y)⁻¹) * k = leftMulGen x' * (leftMulGen y')⁻¹) := by
    intro k
    induction k using lmlt_induction with
    | hgen u =>
      intro x y
      refine ⟨⟨u * x, u * y, ?_⟩, ⟨LeftQuasigroup.ldiv u x, LeftQuasigroup.ldiv u y, ?_⟩⟩
      · calc leftMulGen u * (leftMulGen x * (leftMulGen y)⁻¹) * (leftMulGen u)⁻¹
            = (leftMulGen u * leftMulGen x * (leftMulGen u)⁻¹) *
                (leftMulGen u * leftMulGen y * (leftMulGen u)⁻¹)⁻¹ := by group
          _ = leftMulGen (u * x) * (leftMulGen (u * y))⁻¹ := by
            rw [rack_conj_leftMulGen hr u x, rack_conj_leftMulGen hr u y]
      · calc (leftMulGen u)⁻¹ * (leftMulGen x * (leftMulGen y)⁻¹) * leftMulGen u
            = ((leftMulGen u)⁻¹ * leftMulGen x * leftMulGen u) *
                ((leftMulGen u)⁻¹ * leftMulGen y * leftMulGen u)⁻¹ := by group
          _ = leftMulGen (LeftQuasigroup.ldiv u x) *
                (leftMulGen (LeftQuasigroup.ldiv u y))⁻¹ := by
            rw [rack_inv_conj_leftMulGen hr u x, rack_inv_conj_leftMulGen hr u y]
    | hone =>
      intro x y
      exact ⟨⟨x, y, by simp⟩, ⟨x, y, by simp⟩⟩
    | hmul a b iha ihb =>
      intro x y
      obtain ⟨x₁, y₁, h₁⟩ := (ihb x y).1
      obtain ⟨x₂, y₂, h₂⟩ := (iha x₁ y₁).1
      obtain ⟨x₃, y₃, h₃⟩ := (iha x y).2
      obtain ⟨x₄, y₄, h₄⟩ := (ihb x₃ y₃).2
      refine ⟨⟨x₂, y₂, ?_⟩, ⟨x₄, y₄, ?_⟩⟩
      · calc (a * b) * (leftMulGen x * (leftMulGen y)⁻¹) * (a * b)⁻¹
            = a * (b * (leftMulGen x * (leftMulGen y)⁻¹) * b⁻¹) * a⁻¹ := by group
          _ = a * (leftMulGen x₁ * (leftMulGen y₁)⁻¹) * a⁻¹ := by rw [h₁]
          _ = leftMulGen x₂ * (leftMulGen y₂)⁻¹ := h₂
      · calc (a * b)⁻¹ * (leftMulGen x * (leftMulGen y)⁻¹) * (a * b)
            = b⁻¹ * (a⁻¹ * (leftMulGen x * (leftMulGen y)⁻¹) * a) * b := by group
          _ = b⁻¹ * (leftMulGen x₃ * (leftMulGen y₃)⁻¹) * b := by rw [h₃]
          _ = leftMulGen x₄ * (leftMulGen y₄)⁻¹ := h₄
    | hinv a iha =>
      intro x y
      exact ⟨(iha x y).2, by simpa only [inv_inv] using (iha x y).1⟩
  exact (hpair k x y).1

/-- Every affine left quasigroup $\mathrm{Aff}(A, g, f, c)$ is abelian
(`Galois_3.tex:1098-1133`). -/
theorem AffineLQ.isAbelianLQ {A : Type*} [AddCommGroup A] (g : AddMonoid.End A)
    (f : A ≃+ A) (c : A) : IsAbelianLQ (AffineLQ A g f c) := by
  have hker : Con.ker (CentralExt.proj₁ :
      CentralExt PUnit.{1} A g f (fun _ _ ↦ c) →ₙ* PUnit.{1}) = ⊤ :=
    Congruence.ext fun _ _ ↦ ⟨fun _ ↦ trivial, fun _ ↦ rfl⟩
  have hcent : IsCentralCon (⊤ : Con (CentralExt PUnit.{1} A g f (fun _ _ ↦ c))) :=
    hker ▸ isCentralCon_ker_proj₁
  have hab : IsAbelianLQ (CentralExt PUnit.{1} A g f (fun _ _ ↦ c)) :=
    top_le_iff.mp (le_centerCon_iff.mpr hcent)
  exact (isAbelianLQ_of_mulEquiv
    (punitEquivAffineLQ c : CentralExt PUnit.{1} A g f (fun _ _ ↦ c) ≃* _)).mp hab

end RackAndAffineHelpers

/-! ### `SmallQuandle(8, 1)` and Refutation of `Lemma \ref{CDSg for affine}` -/

section SmallQuandle81Section

/-- Additive automorphism `(a, b) ↦ (b, a + b)` on `ZMod 2 × ZMod 2` of order 3. -/
@[expose] def omega4 : (ZMod 2 × ZMod 2) ≃+ (ZMod 2 × ZMod 2) where
  toFun p := (p.2, p.1 + p.2)
  invFun p := (p.1 + p.2, p.1)
  left_inv p := by
    rcases p with ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> rfl
  right_inv p := by
    rcases p with ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> rfl
  map_add' p q := Prod.ext rfl (add_add_add_comm p.1 q.1 p.2 q.2)

@[simp]
theorem omega4_apply (p : ZMod 2 × ZMod 2) : omega4 p = (p.2, p.1 + p.2) := rfl

@[simp]
theorem omega4_symm_apply (p : ZMod 2 × ZMod 2) : omega4.symm p = (p.1 + p.2, p.1) := rfl

/-- The 4-element tetrahedron quandle $\mathrm{Aff}(\mathbb{Z}_2^2, 1 - \omega_4, \omega_4, 0)$. -/
abbrev Tet4 : Type :=
  AffineLQ (ZMod 2 × ZMod 2) (oneSubEnd omega4) omega4 0

namespace Tet4

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod2_neg_eq (a : ZMod 2) : -a = a := by
  fin_cases a <;> rfl

private lemma oneSubEnd_eq (p : ZMod 2 × ZMod 2) : oneSubEnd omega4 p = omega4.symm p := by
  rcases p with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> rfl

private def tetMul (x y : ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 :=
  (x.1 + x.2 + y.2, x.1 + y.1 + y.2)

private def tetLdiv (x y : ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 :=
  (x.2 + y.1 + y.2, x.1 + x.2 + y.1)

private lemma val_mul_eq (x y : Tet4) : (x * y).val = tetMul x.val y.val := by
  rw [AffineLQ.val_mul, add_zero, oneSubEnd_eq, omega4_symm_apply, omega4_apply]
  exact Prod.ext rfl (add_assoc _ _ _).symm

private lemma val_ldiv_eq (x y : Tet4) :
    (LeftQuasigroup.ldiv x y).val = tetLdiv x.val y.val := by
  rw [AffineLQ.val_ldiv, sub_zero, oneSubEnd_eq]
  have hdec : ∀ xv yv : ZMod 2 × ZMod 2,
      omega4.symm (yv - omega4.symm xv) = tetLdiv xv yv := by decide
  exact hdec x.val y.val

/-- `Tet4` is a quandle. -/
theorem isQuandle : IsQuandle Tet4 :=
  AffineLQ.isQuandle_of_one_sub

/-- `Tet4` is nonempty. -/
theorem nonempty : Nonempty Tet4 := inferInstance

/-- `Tet4` is nontrivial. -/
theorem nontrivial : Nontrivial Tet4 := inferInstance

/-- `Tet4` is latin. -/
theorem isLatin : IsLatin Tet4 := fun y ↦ by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun z ↦ ⟨omega4 (z.val - omega4 y.val)⟩, fun x ↦ ?_, fun z ↦ ?_⟩
  · refine AffineLQ.ext ?_
    dsimp only
    rw [AffineLQ.val_mul, add_zero, oneSubEnd_eq, add_sub_cancel_right, AddEquiv.apply_symm_apply]
  · refine AffineLQ.ext ?_
    dsimp only
    rw [AffineLQ.val_mul, add_zero, oneSubEnd_eq, AddEquiv.symm_apply_apply, sub_add_cancel]

private lemma orbit_cover_raw (x y z : ZMod 2 × ZMod 2) (hxy : x ≠ y) :
    z = x ∨ z = y ∨ z = tetMul x y ∨ z = tetMul x (tetMul x y) := by
  revert x y z hxy
  decide

private lemma orbit_cover (x y z : Tet4) (hxy : x ≠ y) :
    z = x ∨ z = y ∨ z = x * y ∨ z = x * (x * y) := by
  have hxy' : x.val ≠ y.val := fun h ↦ hxy (AffineLQ.ext h)
  rcases orbit_cover_raw x.val y.val z.val hxy' with h | h | h | h
  · exact Or.inl (AffineLQ.ext h)
  · exact Or.inr (Or.inl (AffineLQ.ext h))
  · exact Or.inr (Or.inr (Or.inl (AffineLQ.ext (by rw [val_mul_eq]; exact h))))
  · exact Or.inr (Or.inr (Or.inr (AffineLQ.ext (by rw [val_mul_eq, val_mul_eq]; exact h))))

/-- `Tet4` is simple. -/
theorem isSimple : IsSimple Tet4 := by
  refine ⟨nontrivial, fun α ↦ ?_⟩
  by_cases hbot : α = ⊥
  · exact Or.inl hbot
  · right
    have hex : ∃ x y : Tet4, α x y ∧ x ≠ y := by
      by_contra hn
      push Not at hn
      apply hbot
      ext x y
      exact ⟨hn x y, fun h ↦ h ▸ α.refl x⟩
    obtain ⟨x, y, hxy, hne⟩ := hex
    have h1 : α x (x * y) := by
      have hm := α.mul_equiv (α.refl x) hxy
      rwa [isQuandle.2 x] at hm
    have h2 : α x (x * (x * y)) := by
      have hm := α.mul_equiv (α.refl x) h1
      rwa [isQuandle.2 x] at hm
    have hall : ∀ z : Tet4, α x z := fun z ↦ by
      rcases orbit_cover x y z hne with rfl | rfl | rfl | rfl
      exacts [α.refl _, hxy, h1, h2]
    ext u v
    exact ⟨fun _ ↦ trivial, fun _ ↦ α.trans (α.symm (hall u)) (hall v)⟩

end Tet4

/-- 2-cocycle on `Tet4` with values in `ZMod 2` defining `SmallQuandle(8, 1)`
(`Galois_3.tex:804-806`). -/
@[expose] def tetCocycle (x y : Tet4) : ZMod 2 :=
  if x ≠ y ∧ x ≠ ⟨(1, 1)⟩ ∧ y ≠ ⟨(1, 1)⟩ then 1 else 0

@[simp]
theorem tetCocycle_apply (x y : Tet4) :
    tetCocycle x y = if x ≠ y ∧ x ≠ ⟨(1, 1)⟩ ∧ y ≠ ⟨(1, 1)⟩ then 1 else 0 := rfl

/-- The 8-element quandle `SmallQuandle(8, 1)` realized as a central extension of `Tet4` by
`ZMod 2` (`Galois_3.tex:804-806, 1332`). -/
abbrev SmallQuandle8_1 : Type :=
  CentralExt Tet4 (ZMod 2) (oneSubEnd (AddEquiv.refl (ZMod 2))) (AddEquiv.refl (ZMod 2))
    tetCocycle

namespace SmallQuandle8_1

private abbrev Sq8 := (ZMod 2 × ZMod 2) × ZMod 2

private def tetTheta (x y : ZMod 2 × ZMod 2) : ZMod 2 :=
  if x ≠ y ∧ x ≠ (1, 1) ∧ y ≠ (1, 1) then 1 else 0

private def sqMul (p q : Sq8) : Sq8 :=
  (Tet4.tetMul p.1 q.1, q.2 + tetTheta p.1 q.1)

private def sqLdiv (p q : Sq8) : Sq8 :=
  (Tet4.tetLdiv p.1 q.1, q.2 + tetTheta p.1 (Tet4.tetLdiv p.1 q.1))

private def toSq8 (p : SmallQuandle8_1) : Sq8 :=
  (p.fst.val, p.snd)

private lemma toSq8_inj {p q : SmallQuandle8_1} (h : toSq8 p = toSq8 q) : p = q :=
  CentralExt.ext (AffineLQ.ext (congrArg Prod.fst h)) (congrArg Prod.snd h)

private lemma tetCocycle_eq_tetTheta (x y : Tet4) :
    tetCocycle x y = tetTheta x.val y.val := by
  have h1 : (x ≠ y) ↔ (x.val ≠ y.val) :=
    not_congr ⟨congrArg AffineLQ.val, fun h ↦ AffineLQ.ext h⟩
  have h2 : (x ≠ (⟨(1, 1)⟩ : Tet4)) ↔ (x.val ≠ (1, 1)) :=
    not_congr ⟨congrArg AffineLQ.val, fun h ↦ AffineLQ.ext h⟩
  have h3 : (y ≠ (⟨(1, 1)⟩ : Tet4)) ↔ (y.val ≠ (1, 1)) :=
    not_congr ⟨congrArg AffineLQ.val, fun h ↦ AffineLQ.ext h⟩
  simp only [tetCocycle_apply, tetTheta, h1, h2, h3]

private lemma oneSubEnd_refl_zmod2 (a : ZMod 2) :
    oneSubEnd (AddEquiv.refl (ZMod 2)) a = 0 :=
  sub_self a

private lemma toSq8_mul (p q : SmallQuandle8_1) :
    toSq8 (p * q) = sqMul (toSq8 p) (toSq8 q) := by
  apply Prod.ext
  · exact Tet4.val_mul_eq p.fst q.fst
  · dsimp only [toSq8, sqMul]
    rw [CentralExt.snd_mul, oneSubEnd_refl_zmod2, AddEquiv.refl_apply, zero_add,
      tetCocycle_eq_tetTheta]

private lemma toSq8_ldiv (p q : SmallQuandle8_1) :
    toSq8 (LeftQuasigroup.ldiv p q) = sqLdiv (toSq8 p) (toSq8 q) := by
  apply Prod.ext
  · exact Tet4.val_ldiv_eq p.fst q.fst
  · dsimp only [toSq8, sqLdiv]
    rw [CentralExt.snd_ldiv, oneSubEnd_refl_zmod2, sub_zero]
    change q.snd - tetCocycle p.fst (LeftQuasigroup.ldiv p.fst q.fst) =
      q.snd + tetTheta p.fst.val (Tet4.tetLdiv p.fst.val q.fst.val)
    rw [sub_eq_add_neg, Tet4.zmod2_neg_eq, tetCocycle_eq_tetTheta, Tet4.val_ldiv_eq]

private lemma tetTheta_rack (x y z : ZMod 2 × ZMod 2) :
    tetTheta y z + tetTheta x (Tet4.tetMul y z) =
      tetTheta x z + tetTheta (Tet4.tetMul x y) (Tet4.tetMul x z) := by
  revert x y z
  decide

private lemma tetCocycle_rack (x y z : Tet4) :
    tetCocycle y z + tetCocycle x (y * z) =
      tetCocycle x z + tetCocycle (x * y) (x * z) := by
  simp only [tetCocycle_eq_tetTheta, Tet4.val_mul_eq]
  exact tetTheta_rack x.val y.val z.val

/-- `SmallQuandle8_1` is a quandle. -/
theorem isQuandle : IsQuandle SmallQuandle8_1 := by
  refine ⟨fun p q r ↦ CentralExt.ext (Tet4.isQuandle.1 p.fst q.fst r.fst) ?_, ?_⟩
  · simp only [CentralExt.snd_mul, oneSubEnd_refl_zmod2, AddEquiv.refl_apply, zero_add]
    rw [add_assoc r.snd, add_assoc r.snd]
    exact congrArg (r.snd + ·) (tetCocycle_rack p.fst q.fst r.fst)
  · rw [CentralExt.isIdempotent_iff]
    exact ⟨Tet4.isQuandle.2, fun a ↦ by simp, fun x ↦ by simp [tetCocycle_apply]⟩

private def pt0 : SmallQuandle8_1 := ⟨⟨(0, 0)⟩, 0⟩
private def pt1 : SmallQuandle8_1 := ⟨⟨(1, 0)⟩, 0⟩
private def pt2 : SmallQuandle8_1 := ⟨⟨(0, 1)⟩, 0⟩

private def g1 : lmlt SmallQuandle8_1 := leftMulGen pt0 * (leftMulGen pt1)⁻¹
private def g2 : lmlt SmallQuandle8_1 := leftMulGen pt0 * (leftMulGen pt2)⁻¹
private def flip : lmlt SmallQuandle8_1 := g1 ^ 2

private lemma toSq8_g1 (p : SmallQuandle8_1) :
    toSq8 (g1.1 p) = sqMul ((0, 0), 0) (sqLdiv ((1, 0), 0) (toSq8 p)) := by
  change toSq8 (pt0 * LeftQuasigroup.ldiv pt1 p) = _
  rw [toSq8_mul, toSq8_ldiv]; rfl

private lemma toSq8_g2 (p : SmallQuandle8_1) :
    toSq8 (g2.1 p) = sqMul ((0, 0), 0) (sqLdiv ((0, 1), 0) (toSq8 p)) := by
  change toSq8 (pt0 * LeftQuasigroup.ldiv pt2 p) = _
  rw [toSq8_mul, toSq8_ldiv]; rfl

private lemma toSq8_flip (p : SmallQuandle8_1) :
    toSq8 (flip.1 p) = ((toSq8 p).1, (toSq8 p).2 + 1) := by
  have h2 : flip = g1 * g1 := by simp [flip, sq]
  rw [h2, Subgroup.coe_mul, Equiv.Perm.mul_apply, toSq8_g1, toSq8_g1]
  have hdec : ∀ s : Sq8,
      sqMul ((0, 0), 0) (sqLdiv ((1, 0), 0) (sqMul ((0, 0), 0) (sqLdiv ((1, 0), 0) s))) =
        (s.1, s.2 + 1) := by decide
  exact hdec (toSq8 p)

private lemma flip_apply (p : SmallQuandle8_1) : flip.1 p = ⟨p.fst, p.snd + 1⟩ :=
  toSq8_inj (toSq8_flip p)

private def z2Pow (u : lmlt SmallQuandle8_1) (a : ZMod 2) : lmlt SmallQuandle8_1 :=
  if a = 0 then 1 else u

@[simp]
private lemma z2Pow_zero (u : lmlt SmallQuandle8_1) : z2Pow u 0 = 1 := rfl

@[simp]
private lemma z2Pow_one (u : lmlt SmallQuandle8_1) : z2Pow u 1 = u := rfl

private def q8Elem (a b c : ZMod 2) : lmlt SmallQuandle8_1 :=
  z2Pow flip a * z2Pow g1 b * z2Pow g2 c

private lemma q8Elem_zero : q8Elem 0 0 0 = 1 := by
  simp [q8Elem]

private lemma zmod2_add_one_one : (1 + 1 : ZMod 2) = 0 := rfl

private def sq8Z2Pow (f : Sq8 → Sq8) (a : ZMod 2) (s : Sq8) : Sq8 :=
  if a = 0 then s else f s

@[simp]
private lemma sq8Z2Pow_zero (f : Sq8 → Sq8) (s : Sq8) : sq8Z2Pow f 0 s = s := rfl

@[simp]
private lemma sq8Z2Pow_one (f : Sq8 → Sq8) (s : Sq8) : sq8Z2Pow f 1 s = f s := rfl

private def sq8Q8Fun (a b c : ZMod 2) (s : Sq8) : Sq8 :=
  sq8Z2Pow (fun u ↦ (u.1, u.2 + 1)) a
    (sq8Z2Pow (fun u ↦ sqMul ((0, 0), 0) (sqLdiv ((1, 0), 0) u)) b
      (sq8Z2Pow (fun u ↦ sqMul ((0, 0), 0) (sqLdiv ((0, 1), 0) u)) c s))

private lemma toSq8_q8Elem (a b c : ZMod 2) (p : SmallQuandle8_1) :
    toSq8 ((q8Elem a b c).1 p) = sq8Q8Fun a b c (toSq8 p) := by
  rcases Tet4.zmod2_cases a with rfl | rfl <;>
    rcases Tet4.zmod2_cases b with rfl | rfl <;>
    rcases Tet4.zmod2_cases c with rfl | rfl <;>
    simp [q8Elem, sq8Q8Fun, toSq8_flip, toSq8_g1, toSq8_g2]

private lemma q8Elem_mul_flip (a b c : ZMod 2) :
    q8Elem a b c * flip = q8Elem (a + 1) b c := by
  refine Subtype.ext (Equiv.Perm.ext fun p ↦ toSq8_inj ?_)
  rw [Subgroup.coe_mul, Equiv.Perm.mul_apply, toSq8_q8Elem, toSq8_flip, toSq8_q8Elem]
  have hdec : ∀ (x y z : ZMod 2) (s : Sq8),
      sq8Q8Fun x y z (s.1, s.2 + 1) = sq8Q8Fun (x + 1) y z s := by decide
  exact hdec a b c (toSq8 p)

private lemma q8Elem_mul_g1 (a b c : ZMod 2) :
    q8Elem a b c * g1 = q8Elem (a + b + c) (b + 1) c := by
  refine Subtype.ext (Equiv.Perm.ext fun p ↦ toSq8_inj ?_)
  rw [Subgroup.coe_mul, Equiv.Perm.mul_apply, toSq8_q8Elem, toSq8_g1, toSq8_q8Elem]
  have hdec : ∀ (x y z : ZMod 2) (s : Sq8),
      sq8Q8Fun x y z (sqMul ((0, 0), 0) (sqLdiv ((1, 0), 0) s)) =
        sq8Q8Fun (x + y + z) (y + 1) z s := by decide
  exact hdec a b c (toSq8 p)

private lemma q8Elem_mul_g2 (a b c : ZMod 2) :
    q8Elem a b c * g2 = q8Elem (a + c) b (c + 1) := by
  refine Subtype.ext (Equiv.Perm.ext fun p ↦ toSq8_inj ?_)
  rw [Subgroup.coe_mul, Equiv.Perm.mul_apply, toSq8_q8Elem, toSq8_g2, toSq8_q8Elem]
  have hdec : ∀ (x y z : ZMod 2) (s : Sq8),
      sq8Q8Fun x y z (sqMul ((0, 0), 0) (sqLdiv ((0, 1), 0) s)) =
        sq8Q8Fun (x + z) y (z + 1) s := by decide
  exact hdec a b c (toSq8 p)

private lemma q8Elem_mul_mem (a₁ b₁ c₁ a₂ b₂ c₂ : ZMod 2) :
    ∃ a b c : ZMod 2, q8Elem a₁ b₁ c₁ * q8Elem a₂ b₂ c₂ = q8Elem a b c := by
  have hstep : ∀ (u₁ u₂ u₃ : lmlt SmallQuandle8_1),
      (∀ x y z, ∃ a b c, q8Elem x y z * u₁ = q8Elem a b c) →
      (∀ x y z, ∃ a b c, q8Elem x y z * u₂ = q8Elem a b c) →
      (∀ x y z, ∃ a b c, q8Elem x y z * u₃ = q8Elem a b c) →
      ∃ a b c, q8Elem a₁ b₁ c₁ * (u₁ * u₂ * u₃) = q8Elem a b c := by
    intro u₁ u₂ u₃ h1 h2 h3
    obtain ⟨x₁, y₁, z₁, hx₁⟩ := h1 a₁ b₁ c₁
    obtain ⟨x₂, y₂, z₂, hx₂⟩ := h2 x₁ y₁ z₁
    obtain ⟨x₃, y₃, z₃, hx₃⟩ := h3 x₂ y₂ z₂
    refine ⟨x₃, y₃, z₃, ?_⟩
    rw [← mul_assoc, ← mul_assoc, hx₁, hx₂, hx₃]
  refine hstep (z2Pow flip a₂) (z2Pow g1 b₂) (z2Pow g2 c₂) ?_ ?_ ?_
  · rcases Tet4.zmod2_cases a₂ with rfl | rfl
    · intro x y z; exact ⟨x, y, z, by simp⟩
    · intro x y z; exact ⟨_, _, _, by simpa using q8Elem_mul_flip x y z⟩
  · rcases Tet4.zmod2_cases b₂ with rfl | rfl
    · intro x y z; exact ⟨x, y, z, by simp⟩
    · intro x y z; exact ⟨_, _, _, by simpa using q8Elem_mul_g1 x y z⟩
  · rcases Tet4.zmod2_cases c₂ with rfl | rfl
    · intro x y z; exact ⟨x, y, z, by simp⟩
    · intro x y z; exact ⟨_, _, _, by simpa using q8Elem_mul_g2 x y z⟩

private lemma q8Elem_inv_mem (a b c : ZMod 2) :
    ∃ a' b' c' : ZMod 2, (q8Elem a b c)⁻¹ = q8Elem a' b' c' := by
  refine ⟨a + b + c + b * c, b, c, (mul_eq_one_iff_eq_inv.mp ?_).symm⟩
  refine Subtype.ext (Equiv.Perm.ext fun p ↦ toSq8_inj ?_)
  rw [Subgroup.coe_mul, Equiv.Perm.mul_apply, toSq8_q8Elem, toSq8_q8Elem]
  have hdec : ∀ (x y z : ZMod 2) (s : Sq8),
      sq8Q8Fun (x + y + z + y * z) y z (sq8Q8Fun x y z s) = s := by decide
  exact hdec a b c (toSq8 p)

private lemma leftMulGen_eq_fst (p : SmallQuandle8_1) :
    leftMulGen p = leftMulGen ⟨p.fst, 0⟩ := by
  refine Subtype.ext (Equiv.Perm.ext fun q ↦ CentralExt.ext rfl ?_)
  simp

private def q8CoordsRaw (x y : ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 × ZMod 2 :=
  if x = y then (0, 0, 0)
  else if x = (0, 0) then
    if y = (1, 0) then (0, 1, 0)
    else if y = (0, 1) then (0, 0, 1)
    else (0, 1, 1)
  else if x = (1, 0) then
    if y = (0, 0) then (1, 1, 0)
    else if y = (0, 1) then (1, 1, 1)
    else (0, 0, 1)
  else if x = (0, 1) then
    if y = (0, 0) then (1, 0, 1)
    else if y = (1, 0) then (0, 1, 1)
    else (1, 1, 0)
  else
    if y = (0, 0) then (1, 1, 1)
    else if y = (1, 0) then (1, 0, 1)
    else (0, 1, 0)

private lemma leftMulGen_tet_mul_inv_eq_q8Elem (x y : Tet4) :
    leftMulGen (⟨x, 0⟩ : SmallQuandle8_1) * (leftMulGen ⟨y, 0⟩)⁻¹ =
      q8Elem (q8CoordsRaw x.val y.val).1 (q8CoordsRaw x.val y.val).2.1
        (q8CoordsRaw x.val y.val).2.2 := by
  refine Subtype.ext (Equiv.Perm.ext fun p ↦ toSq8_inj ?_)
  change toSq8 ((⟨x, 0⟩ : SmallQuandle8_1) * LeftQuasigroup.ldiv ⟨y, 0⟩ p) = _
  rw [toSq8_mul, toSq8_ldiv, toSq8_q8Elem]
  have hdec : ∀ (xv yv : ZMod 2 × ZMod 2) (s : Sq8),
      sqMul (xv, 0) (sqLdiv (yv, 0) s) =
        sq8Q8Fun (q8CoordsRaw xv yv).1 (q8CoordsRaw xv yv).2.1 (q8CoordsRaw xv yv).2.2 s := by
    decide
  exact hdec x.val y.val (toSq8 p)

private lemma z2Pow_mem_dis {u : lmlt SmallQuandle8_1} (hu : u ∈ dis SmallQuandle8_1)
    (a : ZMod 2) : z2Pow u a ∈ dis SmallQuandle8_1 := by
  rcases Tet4.zmod2_cases a with rfl | rfl
  · exact (dis SmallQuandle8_1).one_mem
  · simpa using hu

private lemma mem_dis_iff_q8Elem (g : lmlt SmallQuandle8_1) :
    g ∈ dis SmallQuandle8_1 ↔ ∃ a b c : ZMod 2, g = q8Elem a b c := by
  refine ⟨fun hg ↦ ?_, ?_⟩
  · rw [dis_def, disRel_def] at hg
    induction hg using Subgroup.closure_induction with
    | mem _ hm =>
      rcases hm with ⟨k, x, y, _, rfl⟩
      obtain ⟨x', y', heq⟩ := rack_conj_leftMulGen_mul_inv isQuandle.1 k x y
      rw [mul_assoc k (leftMulGen x) (leftMulGen y)⁻¹, heq,
        leftMulGen_eq_fst x', leftMulGen_eq_fst y', leftMulGen_tet_mul_inv_eq_q8Elem]
      exact ⟨_, _, _, rfl⟩
    | one => exact ⟨0, 0, 0, q8Elem_zero.symm⟩
    | mul _ _ _ _ iha ihb =>
      obtain ⟨a₁, b₁, c₁, rfl⟩ := iha
      obtain ⟨a₂, b₂, c₂, rfl⟩ := ihb
      exact q8Elem_mul_mem a₁ b₁ c₁ a₂ b₂ c₂
    | inv _ _ iha =>
      obtain ⟨a, b, c, rfl⟩ := iha
      exact q8Elem_inv_mem a b c
  · rintro ⟨a, b, c, rfl⟩
    have hg1 : g1 ∈ dis SmallQuandle8_1 := leftMulGen_mul_inv_mem_disRel trivial
    have hg2 : g2 ∈ dis SmallQuandle8_1 := leftMulGen_mul_inv_mem_disRel trivial
    have hflip : flip ∈ dis SmallQuandle8_1 := (dis SmallQuandle8_1).pow_mem hg1 2
    exact (dis SmallQuandle8_1).mul_mem
      ((dis SmallQuandle8_1).mul_mem (z2Pow_mem_dis hflip a) (z2Pow_mem_dis hg1 b))
      (z2Pow_mem_dis hg2 c)

private lemma reach_from_pt0 (p : SmallQuandle8_1) :
    ∃ a b c : ZMod 2, (q8Elem a b c).1 pt0 = p := by
  rcases p with ⟨⟨x⟩, s⟩
  refine ⟨if x = (0, 1) then s + 1 else s,
    if x = (1, 1) ∨ x = (0, 1) then 1 else 0,
    if x = (1, 0) ∨ x = (0, 1) then 1 else 0, ?_⟩
  apply toSq8_inj
  rw [toSq8_q8Elem]
  have hdec : ∀ (xv : ZMod 2 × ZMod 2) (sv : ZMod 2),
      sq8Q8Fun (if xv = (0, 1) then sv + 1 else sv)
        (if xv = (1, 1) ∨ xv = (0, 1) then 1 else 0)
        (if xv = (1, 0) ∨ xv = (0, 1) then 1 else 0) ((0, 0), 0) = (xv, sv) := by
    decide
  exact hdec x s

/-- `SmallQuandle8_1` is connected by its displacement group (`Galois_3.tex:804-806`). -/
theorem isConnectedBy_dis : IsConnectedBy SmallQuandle8_1 (dis SmallQuandle8_1) := by
  rw [isConnectedBy_iff]
  intro p q
  obtain ⟨a₁, b₁, c₁, hp⟩ := reach_from_pt0 p
  obtain ⟨a₂, b₂, c₂, hq⟩ := reach_from_pt0 q
  refine ⟨q8Elem a₁ b₁ c₁ * (q8Elem a₂ b₂ c₂)⁻¹, (dis SmallQuandle8_1).mul_mem
    ((mem_dis_iff_q8Elem _).mpr ⟨a₁, b₁, c₁, rfl⟩)
    ((dis SmallQuandle8_1).inv_mem ((mem_dis_iff_q8Elem _).mpr ⟨a₂, b₂, c₂, rfl⟩)), ?_⟩
  change p = (q8Elem a₁ b₁ c₁).1 (((q8Elem a₂ b₂ c₂)⁻¹).1 q)
  have hcancel : ((q8Elem a₂ b₂ c₂)⁻¹).1 ((q8Elem a₂ b₂ c₂).1 pt0) = pt0 := by
    change ((q8Elem a₂ b₂ c₂)⁻¹ * q8Elem a₂ b₂ c₂).1 pt0 = pt0
    rw [inv_mul_cancel]
    rfl
  rw [← hq, hcancel, hp]

/-- `SmallQuandle8_1` is connected. -/
theorem isConnected : IsConnected SmallQuandle8_1 :=
  isConnectedBy_dis.isConnected

/-- `SmallQuandle8_1` is not abelian because `dis SmallQuandle8_1` is non-abelian. -/
theorem not_isAbelianLQ : ¬ IsAbelianLQ SmallQuandle8_1 := by
  intro hab
  rw [isAbelianLQ_iff] at hab
  have hcent : Centralizes (⊤ : Con SmallQuandle8_1) ⊤ ⊥ :=
    isCentralCon_iff.mp (hab ▸ isCentralCon_centerCon SmallQuandle8_1)
  have hcomm := centralizes_disRel_comm hcent g1 (leftMulGen_mul_inv_mem_disRel trivial)
    g2 (leftMulGen_mul_inv_mem_disRel trivial)
  have hpt : toSq8 ((g1 * g2).1 pt0) = toSq8 ((g2 * g1).1 pt0) :=
    congrArg (fun k : lmlt _ ↦ toSq8 (k.1 pt0)) hcomm
  simp only [Subgroup.coe_mul, Equiv.Perm.mul_apply, toSq8_g1, toSq8_g2] at hpt
  exact absurd hpt (by decide)

private lemma ker_le_of_fiber (α : Con SmallQuandle8_1) {x : Tet4} (hx : α ⟨x, 0⟩ ⟨x, 1⟩) :
    Con.ker CentralExt.proj₁ ≤ α := by
  have hall : ∀ y : Tet4, α ⟨y, 0⟩ ⟨y, 1⟩ := fun y ↦ by
    obtain ⟨z, hz⟩ := (Tet4.isLatin x).2 y
    have hm := α.mul_equiv (α.refl ⟨z, 0⟩) hx
    have h0 : (⟨z, 0⟩ : SmallQuandle8_1) * ⟨x, 0⟩ = ⟨y, tetCocycle z x⟩ := by
      refine CentralExt.ext hz ?_
      simp
    have h1 : (⟨z, 0⟩ : SmallQuandle8_1) * ⟨x, 1⟩ = ⟨y, 1 + tetCocycle z x⟩ := by
      refine CentralExt.ext hz ?_
      simp
    rw [h0, h1] at hm
    rcases Tet4.zmod2_cases (tetCocycle z x) with hc | hc <;> rw [hc] at hm
    · simpa using hm
    · exact α.symm (by simpa [zmod2_add_one_one] using hm)
  rintro ⟨x₁, a⟩ ⟨x₂, b⟩ hxy
  rw [Con.ker_rel, CentralExt.proj₁_apply, CentralExt.proj₁_apply] at hxy
  obtain rfl : x₁ = x₂ := hxy
  rcases Tet4.zmod2_cases a with rfl | rfl <;> rcases Tet4.zmod2_cases b with rfl | rfl
  · exact α.refl _
  · exact hall x₁
  · exact α.symm (hall x₁)
  · exact α.refl _

private lemma fiber_01_of_ne (α : Con SmallQuandle8_1) {x : Tet4} {a b : ZMod 2}
    (hab : a ≠ b) (h : α ⟨x, a⟩ ⟨x, b⟩) : α ⟨x, 0⟩ ⟨x, 1⟩ := by
  rcases Tet4.zmod2_cases a with rfl | rfl <;> rcases Tet4.zmod2_cases b with rfl | rfl
  · exact absurd rfl hab
  · exact h
  · exact α.symm h
  · exact absurd rfl hab

/-- `SmallQuandle8_1` has only the three congruences `⊥`, `Con.ker CentralExt.proj₁`, and `⊤`. -/
theorem con_eq_bot_or_ker_or_top (α : Con SmallQuandle8_1) :
    α = ⊥ ∨ α = Con.ker CentralExt.proj₁ ∨ α = ⊤ := by
  by_cases hle : α ≤ Con.ker CentralExt.proj₁
  · by_cases hbot : α = ⊥
    · exact Or.inl hbot
    · right; left
      refine le_antisymm hle ?_
      have hex : ∃ p q : SmallQuandle8_1, α p q ∧ p ≠ q := by
        by_contra hn
        push Not at hn
        apply hbot
        ext p q
        exact ⟨hn p q, fun h ↦ h ▸ α.refl p⟩
      obtain ⟨⟨x, a⟩, ⟨y, b⟩, hpq, hne⟩ := hex
      have hfst : x = y := hle hpq
      subst hfst
      have hab : a ≠ b := fun h ↦ hne (congrArg (CentralExt.mk x) h)
      exact ker_le_of_fiber α (fiber_01_of_ne α hab hpq)
  · right; right
    refine eq_top_iff.mpr ?_
    have hex : ∃ p q : SmallQuandle8_1, α p q ∧ p.fst ≠ q.fst := by
      by_contra hn
      push Not at hn
      exact hle hn
    obtain ⟨p, q, hpq, hne⟩ := hex
    have hp1 : α p (p * q) := by
      have hm := α.mul_equiv (α.refl p) hpq
      rwa [isQuandle.2 p] at hm
    have hp2 : α p (p * (p * q)) := by
      have hm := α.mul_equiv (α.refl p) hp1
      rwa [isQuandle.2 p] at hm
    have hhit : ∀ z : Tet4, ∃ c : ZMod 2, α p ⟨z, c⟩ := fun z ↦ by
      rcases Tet4.orbit_cover p.fst q.fst z hne with h | h | h | h
      · exact ⟨p.snd, by rw [h]; exact α.refl p⟩
      · exact ⟨q.snd, by rw [h]; exact hpq⟩
      · exact ⟨(p * q).snd, by rw [h]; exact hp1⟩
      · exact ⟨(p * (p * q)).snd, by rw [h]; exact hp2⟩
    obtain ⟨s₀, hs₀⟩ := hhit ⟨(0, 0)⟩
    obtain ⟨s₁, hs₁⟩ := hhit ⟨(1, 0)⟩
    obtain ⟨s₂, hs₂⟩ := hhit ⟨(0, 1)⟩
    let r₀ : SmallQuandle8_1 := ⟨⟨(0, 0)⟩, s₀⟩
    let r₁ : SmallQuandle8_1 := ⟨⟨(1, 0)⟩, s₁⟩
    let r₂ : SmallQuandle8_1 := ⟨⟨(0, 1)⟩, s₂⟩
    have h01 : α r₀ r₁ := α.trans (α.symm hs₀) hs₁
    have h12 : α r₁ r₂ := α.trans (α.symm hs₁) hs₂
    have h20 : α r₂ r₀ := α.trans (α.symm hs₂) hs₀
    have hr01 : α ⟨⟨(0, 1)⟩, s₁ + 1⟩ ⟨⟨(0, 1)⟩, s₂⟩ := by
      have hm := α.mul_equiv (α.refl r₀) h01
      rw [isQuandle.2 r₀] at hm
      have heq : r₀ * r₁ = ⟨⟨(0, 1)⟩, s₁ + 1⟩ := by
        apply toSq8_inj
        rw [toSq8_mul]
        have hdec : sqMul ((0, 0), s₀) ((1, 0), s₁) = ((0, 1), s₁ + 1) := by
          simp [sqMul, Tet4.tetMul, tetTheta]
        exact hdec
      rw [heq] at hm
      exact α.trans (α.symm hm) (α.trans h01 h12)
    have hr12 : α ⟨⟨(0, 0)⟩, s₂ + 1⟩ ⟨⟨(0, 0)⟩, s₀⟩ := by
      have hm := α.mul_equiv (α.refl r₁) h12
      rw [isQuandle.2 r₁] at hm
      have heq : r₁ * r₂ = ⟨⟨(0, 0)⟩, s₂ + 1⟩ := by
        apply toSq8_inj
        rw [toSq8_mul]
        have hdec : sqMul ((1, 0), s₁) ((0, 1), s₂) = ((0, 0), s₂ + 1) := by
          simp [sqMul, Tet4.tetMul, tetTheta, zmod2_add_one_one]
        exact hdec
      rw [heq] at hm
      exact α.trans (α.symm hm) (α.trans h12 h20)
    have hr20 : α ⟨⟨(1, 0)⟩, s₀ + 1⟩ ⟨⟨(1, 0)⟩, s₁⟩ := by
      have hm := α.mul_equiv (α.refl r₂) h20
      rw [isQuandle.2 r₂] at hm
      have heq : r₂ * r₀ = ⟨⟨(1, 0)⟩, s₀ + 1⟩ := by
        apply toSq8_inj
        rw [toSq8_mul]
        have hdec : sqMul ((0, 1), s₂) ((0, 0), s₀) = ((1, 0), s₀ + 1) := by
          simp [sqMul, Tet4.tetMul, tetTheta]
        exact hdec
      rw [heq] at hm
      exact α.trans (α.symm hm) (α.trans h20 h01)
    have hker : Con.ker CentralExt.proj₁ ≤ α := by
      by_cases e1 : s₁ + 1 = s₂
      · by_cases e2 : s₂ + 1 = s₀
        · by_cases e3 : s₀ + 1 = s₁
          · exfalso
            have hdec : ∀ a b c : ZMod 2, a + 1 = b → b + 1 = c → c + 1 = a → False := by decide
            exact hdec s₁ s₂ s₀ e1 e2 e3
          · exact ker_le_of_fiber α (fiber_01_of_ne α e3 hr20)
        · exact ker_le_of_fiber α (fiber_01_of_ne α e2 hr12)
      · exact ker_le_of_fiber α (fiber_01_of_ne α e1 hr01)
    have hall : ∀ u : SmallQuandle8_1, α p u := fun u ↦ by
      obtain ⟨c, hc⟩ := hhit u.fst
      have hku : (Con.ker (CentralExt.proj₁ : SmallQuandle8_1 →ₙ* Tet4)) ⟨u.fst, c⟩ u := rfl
      exact α.trans hc (hker hku)
    exact fun u v _ ↦ α.trans (α.symm (hall u)) (hall v)

/-- The center congruence of `SmallQuandle8_1` equals `Con.ker CentralExt.proj₁`. -/
theorem centerCon_eq : centerCon SmallQuandle8_1 = Con.ker CentralExt.proj₁ := by
  have hle : Con.ker (CentralExt.proj₁ : SmallQuandle8_1 →ₙ* Tet4) ≤ centerCon SmallQuandle8_1 :=
    ker_proj₁_le_centerCon
  rcases con_eq_bot_or_ker_or_top (centerCon SmallQuandle8_1) with hbot | hker | htop
  · exfalso
    have h01 : Con.ker (CentralExt.proj₁ : SmallQuandle8_1 →ₙ* Tet4)
        ⟨⟨(0, 0)⟩, 0⟩ ⟨⟨(0, 0)⟩, 1⟩ := rfl
    have hbot01 := hle h01
    rw [hbot, Congruence.bot_rel] at hbot01
    exact absurd (congrArg CentralExt.snd hbot01) (by decide)
  · exact hker
  · exact (not_isAbelianLQ htop).elim

/-- `SmallQuandle8_1` is nilpotent of length `2` (`Galois_3.tex:1332`). -/
theorem isNilpotentOfLength_two : IsNilpotentOfLength SmallQuandle8_1 2 := by
  have hquot_ab : IsAbelianLQ (Quot (upperCenter SmallQuandle8_1 1)) := by
    have hu1 :
        upperCenter SmallQuandle8_1 1 = Con.ker (CentralExt.proj₁ : SmallQuandle8_1 →ₙ* Tet4) :=
      (upperCenter_one _).trans centerCon_eq
    have heq : ∀ α β : Con SmallQuandle8_1, α = β →
        IsAbelianLQ (Quot α) → IsAbelianLQ (Quot β) := by
      rintro α _ rfl h; exact h
    refine heq _ _ hu1.symm ?_
    exact (isAbelianLQ_of_mulEquiv
      (quotKerEquivOfSurjective CentralExt.proj₁ CentralExt.proj₁_surjective)).mpr
      (AffineLQ.isAbelianLQ _ _ _)
  have hq : quotCon (upperCenter_le_succ SmallQuandle8_1 1) = ⊤ := by
    rw [quotCon_upperCenter_succ]
    exact isAbelianLQ_iff.mp hquot_ab
  rw [isNilpotentOfLength_iff]
  ext x y
  simp only [Congruence.top_rel, iff_true]
  exact (quotCon_rel (upperCenter_le_succ SmallQuandle8_1 1) x y).mp (by rw [hq]; trivial)

/-- `SmallQuandle8_1` is nilpotent (`Galois_3.tex:1332`). -/
theorem isNilpotent : IsNilpotent SmallQuandle8_1 :=
  ⟨2, isNilpotentOfLength_two⟩

private lemma mem_disUpper_ker_iff (g : lmlt SmallQuandle8_1) :
    g ∈ disUpperCon (Con.ker CentralExt.proj₁) ↔ g = 1 ∨ g = flip := by
  refine ⟨fun ⟨hg_dis, hg_act⟩ ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨a, b, c, rfl⟩ := (mem_dis_iff_q8Elem g).mp hg_dis
    have hfst : (toSq8 ((q8Elem a b c).1 pt0)).1 = (toSq8 pt0).1 :=
      congrArg AffineLQ.val (hg_act pt0)
    rw [toSq8_q8Elem] at hfst
    have hbc : b = 0 ∧ c = 0 := by
      rcases Tet4.zmod2_cases b with rfl | rfl <;> rcases Tet4.zmod2_cases c with rfl | rfl
      · exact ⟨rfl, rfl⟩
      · exfalso; rcases Tet4.zmod2_cases a with rfl | rfl <;> exact absurd hfst (by decide)
      · exfalso; rcases Tet4.zmod2_cases a with rfl | rfl <;> exact absurd hfst (by decide)
      · exfalso; rcases Tet4.zmod2_cases a with rfl | rfl <;> exact absurd hfst (by decide)
    rcases hbc with ⟨rfl, rfl⟩
    rcases Tet4.zmod2_cases a with rfl | rfl
    · left; exact q8Elem_zero
    · right; simp [q8Elem]
  · rcases h with rfl | rfl
    · exact (disUpperCon (Con.ker CentralExt.proj₁)).toSubgroup.one_mem
    · refine ⟨(dis SmallQuandle8_1).pow_mem (leftMulGen_mul_inv_mem_disRel trivial) 2,
        fun p ↦ ?_⟩
      change CentralExt.proj₁ (flip.1 p) = CentralExt.proj₁ p
      rw [flip_apply]
      rfl

private lemma orbitCongruence_disUpper_ker :
    orbitCongruence (disUpperCon (Con.ker (CentralExt.proj₁ : SmallQuandle8_1 →ₙ* Tet4))) =
      Con.ker (CentralExt.proj₁ : SmallQuandle8_1 →ₙ* Tet4) := by
  refine le_antisymm (orbitCongruence_disUpperCon_le _) ?_
  rintro ⟨x₁, a⟩ ⟨x₂, b⟩ hxy
  rw [Con.ker_rel, CentralExt.proj₁_apply, CentralExt.proj₁_apply] at hxy
  obtain rfl : x₁ = x₂ := hxy
  rcases Tet4.zmod2_cases a with rfl | rfl <;> rcases Tet4.zmod2_cases b with rfl | rfl
  · exact (orbitCongruence _).refl _
  · refine ⟨flip, (mem_disUpper_ker_iff flip).mpr (Or.inr rfl), ?_⟩
    rw [flip_apply]
    rfl
  · refine ⟨flip, (mem_disUpper_ker_iff flip).mpr (Or.inr rfl), ?_⟩
    rw [flip_apply, zero_add]
  · exact (orbitCongruence _).refl _

/-- `SmallQuandle8_1` has only the three admissible subgroups
`⊥`, `disUpperCon (Con.ker CentralExt.proj₁)`, and `⊤`. -/
theorem admissible_eq_bot_or_disUpper_or_top (N : Admissible SmallQuandle8_1) :
    N = ⊥ ∨ N = disUpperCon (Con.ker CentralExt.proj₁) ∨ N = ⊤ := by
  rcases con_eq_bot_or_ker_or_top (orbitCongruence N) with hbot | hker | htop
  · left
    apply Admissible.ext
    intro g
    change g ∈ N.toSubgroup ↔ g ∈ (⊥ : Subgroup (lmlt SmallQuandle8_1))
    rw [Subgroup.mem_bot]
    refine ⟨fun hg ↦ Subtype.ext (Equiv.Perm.ext fun p ↦ ?_), fun h ↦ h ▸ N.toSubgroup.one_mem⟩
    have horb : orbitCongruence N (g.1 p) p := ⟨g, hg, rfl⟩
    rwa [hbot, Congruence.bot_rel] at horb
  · right; left
    have hle : N ≤ disUpperCon (Con.ker CentralExt.proj₁) := by
      rw [← hker]
      exact admissible_le_disUpperCon_orbitCongruence N
    refine le_antisymm hle ?_
    have hne_bot : N ≠ ⊥ := fun hb ↦ by
      have h01 : Con.ker (CentralExt.proj₁ : SmallQuandle8_1 →ₙ* Tet4)
          ⟨⟨(0, 0)⟩, 0⟩ ⟨⟨(0, 0)⟩, 1⟩ := rfl
      rw [← hker, hb, orbitCongruence_bot, Congruence.bot_rel] at h01
      exact absurd (congrArg CentralExt.snd h01) (by decide)
    have hex : ∃ g ∈ N, g ≠ 1 := by
      by_contra hn
      push Not at hn
      apply hne_bot
      apply Admissible.ext
      intro g
      exact ⟨fun hg ↦ Subgroup.mem_bot.mpr (hn g hg),
        fun hg ↦ (Subgroup.mem_bot.mp hg).symm ▸ N.toSubgroup.one_mem⟩
    obtain ⟨g, hgN, hg1⟩ := hex
    have hflip_mem : flip ∈ N := by
      rcases (mem_disUpper_ker_iff g).mp (hle hgN) with rfl | rfl
      · exact (hg1 rfl).elim
      · exact hgN
    intro u hu
    rcases (mem_disUpper_ker_iff u).mp hu with rfl | rfl
    · exact N.toSubgroup.one_mem
    · exact hflip_mem
  · right; right
    refine eq_top_iff.mpr ?_
    have hdis := (isAdmissible_iff_disRel_orbit_le.mp N.isAdmissible).2.1
    rw [show orbitSetoid N.toSubgroup = (⊤ : Con SmallQuandle8_1).toSetoid from
      congrArg Congruence.toSetoid htop] at hdis
    rw [← disRelCon_top]
    exact hdis

/-- `SmallQuandle8_1` has CDOs (`Galois_3.tex:804-806`). -/
theorem hasCDOs : HasCDOs SmallQuandle8_1 := by
  have horb_top : orbitCongruence (⊤ : Admissible SmallQuandle8_1) = ⊤ := by
    rw [eq_top_iff]
    intro p q _
    obtain ⟨g, hg, rfl⟩ := isConnectedBy_iff.mp isConnectedBy_dis p q
    exact ⟨g, hg, rfl⟩
  refine ⟨fun α ↦ ?_, fun N ↦ ?_⟩
  · rcases con_eq_bot_or_ker_or_top α with rfl | rfl | rfl
    · rw [disUpperCon_bot, orbitCongruence_bot]
    · exact orbitCongruence_disUpper_ker
    · rw [disUpperCon_top, horb_top]
  · rcases admissible_eq_bot_or_disUpper_or_top N with rfl | rfl | rfl
    · rw [orbitCongruence_bot, disUpperCon_bot]
    · rw [orbitCongruence_disUpper_ker]
    · rw [horb_top, disUpperCon_top]

/-- `SmallQuandle8_1` is not faithful because `L_{(x, 0)} = L_{(x, 1)}`. -/
theorem not_isFaithful : ¬ IsFaithful SmallQuandle8_1 := by
  intro hf
  have heq : (⟨⟨(0, 0)⟩, 0⟩ : SmallQuandle8_1) = ⟨⟨(0, 0)⟩, 1⟩ :=
    isFaithful_iff.mp hf _ _ (Equiv.Perm.ext fun p ↦ CentralExt.ext rfl (by
      change ((⟨⟨(0, 0)⟩, 0⟩ : SmallQuandle8_1) * p).snd =
        ((⟨⟨(0, 0)⟩, 1⟩ : SmallQuandle8_1) * p).snd
      rw [CentralExt.snd_mul, CentralExt.snd_mul, oneSubEnd_refl_zmod2, oneSubEnd_refl_zmod2]))
  exact absurd (congrArg CentralExt.snd heq) (by decide)

/-- `SmallQuandle8_1` is not sharp (`disRel (Con.ker proj₁) = ⊥`). -/
theorem not_isSharp : ¬ IsSharp SmallQuandle8_1 := by
  intro hs
  have hker_le : (Con.ker (CentralExt.proj₁ : SmallQuandle8_1 →ₙ* Tet4)).toSetoid ≤
      cayleyKernel SmallQuandle8_1 := by
    intro p q hpq
    rw [cayleyKernel_rel]
    refine Equiv.Perm.ext fun r ↦ CentralExt.ext ?_ ?_
    · change p.fst * r.fst = q.fst * r.fst
      exact congrArg (· * r.fst) hpq
    · change (p * r).snd = (q * r).snd
      have hfst : p.fst = q.fst := hpq
      rw [CentralExt.snd_mul, CentralExt.snd_mul, oneSubEnd_refl_zmod2, oneSubEnd_refl_zmod2, hfst]
  have hdis_bot : disRel (Con.ker (CentralExt.proj₁ : SmallQuandle8_1 →ₙ* Tet4)) = ⊥ :=
    (le_cayleyKernel_iff_disRel_eq_bot _).mp hker_le
  have horb := (isSharp_iff_orbit_disRel_and_disUpper.mp hs
    (Con.ker CentralExt.proj₁)).1
  have hdis_con : disRelCon (Con.ker (CentralExt.proj₁ : SmallQuandle8_1 →ₙ* Tet4)) = ⊥ :=
    Admissible.toSubgroup_injective hdis_bot
  rw [hdis_con, orbitCongruence_bot] at horb
  have h01 : Con.ker (CentralExt.proj₁ : SmallQuandle8_1 →ₙ* Tet4)
      ⟨⟨(0, 0)⟩, 0⟩ ⟨⟨(0, 0)⟩, 1⟩ := rfl
  rw [← horb, Congruence.bot_rel] at h01
  exact absurd (congrArg CentralExt.snd h01) (by decide)

/-- `SmallQuandle8_1` does not have CDSg (`Galois_3.tex:804-806`). -/
theorem not_hasCDSg : ¬ HasCDSg SmallQuandle8_1 :=
  fun h ↦ not_isFaithful h.isFaithful

end SmallQuandle8_1

/-- Refutation of literal `Lemma \ref{CDSg for affine}` (`Galois_3.tex:1270-1272`):
`SmallQuandle8_1` is an idempotent central extension with CDOs whose fiber affine quandle
`AffineLQ (ZMod 2) (oneSubEnd (AddEquiv.refl (ZMod 2))) (AddEquiv.refl (ZMod 2)) 0` is a
2-element projection quandle and hence not superconnected. -/
theorem refuted_cdsg_for_affine :
    ¬ ∀ (Q A : Type) [LeftQuasigroup Q] [Nonempty Q] [AddCommGroup A]
        (f : A ≃+ A) (θ : Q → Q → A),
      Quasigroup.IsIdempotent (CentralExt Q A (oneSubEnd f) f θ) →
      HasCDOs (CentralExt Q A (oneSubEnd f) f θ) →
      IsSuperconnected (AffineLQ A (oneSubEnd f) f 0) := by
  intro h
  have hs := h Tet4 (ZMod 2) (AddEquiv.refl (ZMod 2)) tetCocycle
    SmallQuandle8_1.isQuandle.2 SmallQuandle8_1.hasCDOs
  have hc : IsConnected (AffineLQ (ZMod 2) (oneSubEnd (AddEquiv.refl (ZMod 2)))
      (AddEquiv.refl (ZMod 2)) 0) := hs.isConnected
  rw [isConnected_iff] at hc
  obtain ⟨g, hg⟩ := hc ⟨1⟩ ⟨0⟩
  have hfix : ∀ u : lmlt (AffineLQ (ZMod 2) (oneSubEnd (AddEquiv.refl (ZMod 2)))
      (AddEquiv.refl (ZMod 2)) 0), u = 1 := by
    intro u
    induction u using lmlt_induction with
    | hgen x =>
      ext ⟨y⟩
      simp [AffineLQ.val_mul, oneSubEnd_apply]
    | hone => rfl
    | hmul a b iha ihb => rw [iha, ihb, mul_one]
    | hinv a iha => rw [iha, inv_one]
  rw [hfix g] at hg
  exact absurd (congrArg AffineLQ.val hg) (by decide)

end SmallQuandle81Section

/-! ### `PruferAffine` and Refutation of Affine Remark (`Galois_3.tex:1287`) -/

section PruferAffineSection

/-- Backward shift `single (n + 1) c ↦ single n c`, `single 0 c ↦ 0` on `ℕ →₀ ZMod 2`. -/
@[expose] noncomputable def pruferShift : AddMonoid.End (ℕ →₀ ZMod 2) :=
  Finsupp.comapDomain.addMonoidHom Nat.succ_injective

@[simp]
theorem pruferShift_apply (x : ℕ →₀ ZMod 2) (n : ℕ) : pruferShift x n = x (n + 1) := rfl

@[simp]
theorem pruferShift_single_zero (c : ZMod 2) : pruferShift (Finsupp.single 0 c) = 0 := by
  ext n
  simp

@[simp]
theorem pruferShift_single_succ (m : ℕ) (c : ZMod 2) :
    pruferShift (Finsupp.single (m + 1) c) = Finsupp.single m c := by
  ext n
  simp [Finsupp.single_apply]

@[simp]
theorem pruferShift_mapDomain_succ (x : ℕ →₀ ZMod 2) :
    pruferShift (Finsupp.mapDomain Nat.succ x) = x :=
  Finsupp.comapDomain_mapDomain Nat.succ Nat.succ_injective x

private lemma zmod2_add_self (c : ZMod 2) : c + c = 0 := by
  fin_cases c <;> rfl

private lemma finsupp_zmod2_add_self (x : ℕ →₀ ZMod 2) : x + x = 0 := by
  ext n
  exact zmod2_add_self (x n)

private lemma finsupp_zmod2_neg_eq (x : ℕ →₀ ZMod 2) : -x = x :=
  (eq_neg_of_add_eq_zero_left (finsupp_zmod2_add_self x)).symm

private noncomputable def pruferInvHom : AddMonoid.End (ℕ →₀ ZMod 2) :=
  Finsupp.liftAddHom fun m ↦
    { toFun := fun c ↦ ∑ j ∈ Finset.range (m + 1), Finsupp.single j c
      map_zero' := by simp
      map_add' := fun a b ↦ by
        simp only [Finsupp.single_add, Finset.sum_add_distrib] }

private lemma pruferInvHom_single (m : ℕ) (c : ZMod 2) :
    pruferInvHom (Finsupp.single m c) =
      ∑ j ∈ Finset.range (m + 1), Finsupp.single j c :=
  Finsupp.liftAddHom_apply_single _ m c

private lemma pruferFwd_inv_single (m : ℕ) (c : ZMod 2) :
    (1 + pruferShift) (pruferInvHom (Finsupp.single m c)) = Finsupp.single m c := by
  change pruferInvHom (Finsupp.single m c) + pruferShift (pruferInvHom (Finsupp.single m c)) =
    Finsupp.single m c
  rw [pruferInvHom_single, map_sum]
  have hs : (∑ j ∈ Finset.range (m + 1), pruferShift (Finsupp.single j c)) =
      ∑ j ∈ Finset.range m, Finsupp.single j c := by
    rw [Finset.sum_range_succ']
    simp only [pruferShift_single_zero, add_zero]
    exact Finset.sum_congr rfl fun j _ ↦ pruferShift_single_succ j c
  rw [hs, Finset.sum_range_succ]
  have hzero : (∑ j ∈ Finset.range m, Finsupp.single j c) +
      ∑ j ∈ Finset.range m, Finsupp.single j c = 0 :=
    finsupp_zmod2_add_self _
  rw [add_right_comm, hzero, zero_add]

private lemma pruferInv_fwd_single (m : ℕ) (c : ZMod 2) :
    pruferInvHom ((1 + pruferShift) (Finsupp.single m c)) = Finsupp.single m c := by
  change pruferInvHom (Finsupp.single m c + pruferShift (Finsupp.single m c)) =
    Finsupp.single m c
  cases m with
  | zero =>
    rw [pruferShift_single_zero, add_zero, pruferInvHom_single, Nat.zero_add, Finset.sum_range_one]
  | succ k =>
    rw [pruferShift_single_succ, map_add, pruferInvHom_single, pruferInvHom_single,
      Finset.sum_range_succ _ (k + 1)]
    have hzero : (∑ j ∈ Finset.range (k + 1), Finsupp.single j c) +
        ∑ j ∈ Finset.range (k + 1), Finsupp.single j c = 0 :=
      finsupp_zmod2_add_self _
    rw [add_right_comm, hzero, zero_add]

private lemma pruferInv_left_inv (x : ℕ →₀ ZMod 2) : pruferInvHom (x + pruferShift x) = x := by
  have hhom : pruferInvHom.comp (1 + pruferShift) = (1 : AddMonoid.End (ℕ →₀ ZMod 2)) :=
    Finsupp.addHom_ext pruferInv_fwd_single
  exact DFunLike.congr_fun hhom x

private lemma pruferInv_right_inv (x : ℕ →₀ ZMod 2) :
    pruferInvHom x + pruferShift (pruferInvHom x) = x := by
  have hhom : (1 + pruferShift).comp pruferInvHom = (1 : AddMonoid.End (ℕ →₀ ZMod 2)) :=
    Finsupp.addHom_ext pruferFwd_inv_single
  exact DFunLike.congr_fun hhom x

/-- Additive automorphism `1 + pruferShift` of `ℕ →₀ ZMod 2`. -/
noncomputable def pruferAut : (ℕ →₀ ZMod 2) ≃+ (ℕ →₀ ZMod 2) where
  toFun x := x + pruferShift x
  invFun := pruferInvHom
  left_inv := pruferInv_left_inv
  right_inv := pruferInv_right_inv
  map_add' x y := by simp only [map_add]; abel

@[simp]
theorem pruferAut_apply (x : ℕ →₀ ZMod 2) : pruferAut x = x + pruferShift x := by
  change (x + pruferShift x : ℕ →₀ ZMod 2) = x + pruferShift x
  rfl

/-- Over `ZMod 2`, `oneSubEnd pruferAut = pruferShift`. -/
theorem oneSubEnd_pruferAut : oneSubEnd pruferAut = pruferShift := by
  ext x n
  simp only [oneSubEnd_apply, pruferAut_apply, sub_eq_add_neg]
  rw [add_comm x (pruferShift x), neg_add_rev, finsupp_zmod2_neg_eq, finsupp_zmod2_neg_eq,
    ← add_assoc, finsupp_zmod2_add_self, zero_add]

/-- The affine quandle $\mathrm{Aff}(\bigoplus_{\mathbb{N}} \mathbb{Z}_2, S, 1 + S, 0)$ over
$\bigoplus_{\mathbb{N}} \mathbb{Z}_2$ (`Galois_3.tex:1287`). -/
abbrev PruferAffine : Type :=
  AffineLQ (ℕ →₀ ZMod 2) (oneSubEnd pruferAut) pruferAut 0

namespace PruferAffine

/-- `PruferAffine` is a quandle. -/
theorem isQuandle : IsQuandle PruferAffine :=
  AffineLQ.isQuandle_of_one_sub

private noncomputable def trans (a : ℕ →₀ ZMod 2) : Equiv.Perm PruferAffine where
  toFun z := ⟨z.val + a⟩
  invFun z := ⟨z.val - a⟩
  left_inv z := by ext; simp
  right_inv z := by ext; simp

@[simp]
private lemma trans_apply (a : ℕ →₀ ZMod 2) (z : PruferAffine) :
    trans a z = ⟨z.val + a⟩ := rfl

private lemma trans_zero : trans 0 = 1 := by
  ext z n
  simp

private lemma trans_mul (a b : ℕ →₀ ZMod 2) : trans a * trans b = trans (a + b) := by
  ext z n
  change (z.val + b + a) n = (z.val + (a + b)) n
  rw [add_assoc, add_comm b a]

private lemma trans_inv (a : ℕ →₀ ZMod 2) : (trans a)⁻¹ = trans (-a) := by
  ext z n
  change (z.val - a) n = (z.val + -a) n
  rw [sub_eq_add_neg]

private lemma leftMulGen_mul_inv_eq_trans (x y : PruferAffine) :
    (leftMulGen x * (leftMulGen y)⁻¹).1 = trans (pruferShift (x.val - y.val)) := by
  ext z n
  change ((x * LeftQuasigroup.ldiv y z).val) n = (z.val + pruferShift (x.val - y.val)) n
  simp only [AffineLQ.val_mul, AffineLQ.val_ldiv, sub_zero, add_zero, oneSubEnd_pruferAut]
  rw [AddEquiv.apply_symm_apply, map_sub]
  refine congrArg (fun f : ℕ →₀ ZMod 2 ↦ f n) ?_
  abel

private lemma mem_dis_iff_trans (g : lmlt PruferAffine) :
    g ∈ dis PruferAffine ↔ ∃ a : ℕ →₀ ZMod 2, g.1 = trans a := by
  refine ⟨fun hg ↦ ?_, fun ⟨a, ha⟩ ↦ ?_⟩
  · rw [dis_def, disRel_def] at hg
    induction hg using Subgroup.closure_induction with
    | mem _ hm =>
      rcases hm with ⟨k, x, y, _, rfl⟩
      obtain ⟨x', y', heq⟩ := rack_conj_leftMulGen_mul_inv isQuandle.1 k x y
      rw [mul_assoc k (leftMulGen x) (leftMulGen y)⁻¹, heq, leftMulGen_mul_inv_eq_trans]
      exact ⟨_, rfl⟩
    | one => exact ⟨0, trans_zero.symm⟩
    | mul _ _ _ _ iha ihb =>
      obtain ⟨a, ha⟩ := iha
      obtain ⟨b, hb⟩ := ihb
      exact ⟨a + b, by rw [Subgroup.coe_mul, ha, hb, trans_mul]⟩
    | inv _ _ iha =>
      obtain ⟨a, ha⟩ := iha
      exact ⟨-a, by rw [Subgroup.coe_inv, ha, trans_inv]⟩
  · let u : PruferAffine := ⟨Finsupp.mapDomain Nat.succ a⟩
    let d : lmlt PruferAffine := leftMulGen u * (leftMulGen (⟨0⟩ : PruferAffine))⁻¹
    have hd : d.1 = trans a := by
      rw [leftMulGen_mul_inv_eq_trans]
      have hsub : u.val - (⟨0⟩ : PruferAffine).val = Finsupp.mapDomain Nat.succ a := sub_zero _
      rw [hsub, pruferShift_mapDomain_succ]
    have heq : g = d := Subtype.ext (ha.trans hd.symm)
    rw [heq]
    exact leftMulGen_mul_inv_mem_disRel trivial

/-- `PruferAffine` has CDOs (`Galois_3.tex:1287`). -/
theorem hasCDOs : HasCDOs PruferAffine := by
  refine ⟨fun α ↦ le_antisymm (orbitCongruence_disUpperCon_le α) ?_, fun N ↦ ?_⟩
  · intro x y hxy
    let a := x.val - y.val
    let d : lmlt PruferAffine :=
      leftMulGen ⟨Finsupp.mapDomain Nat.succ a⟩ * (leftMulGen (⟨0⟩ : PruferAffine))⁻¹
    have hd_trans : d.1 = trans a := by
      rw [leftMulGen_mul_inv_eq_trans]
      have hsub : Finsupp.mapDomain Nat.succ a - (⟨0⟩ : PruferAffine).val =
          Finsupp.mapDomain Nat.succ a := sub_zero _
      rw [hsub, pruferShift_mapDomain_succ]
    have hd_dis : d ∈ dis PruferAffine := leftMulGen_mul_inv_mem_disRel trivial
    have hd_act : ∀ z : PruferAffine, α (d.1 z) z := fun z ↦ by
      let u : PruferAffine := ⟨Finsupp.mapDomain Nat.succ (z.val - y.val)⟩
      have hm := α.mul_equiv (α.refl u) (α.ldiv_equiv (α.refl ⟨0⟩) hxy)
      have hux : u * LeftQuasigroup.ldiv ⟨0⟩ x = d.1 z := by
        ext n
        simp only [AffineLQ.val_mul, AffineLQ.val_ldiv, sub_zero, add_zero, oneSubEnd_pruferAut,
          AddEquiv.apply_symm_apply]
        have h0 : pruferShift (⟨0⟩ : PruferAffine).val = 0 := map_zero pruferShift
        have hps : pruferShift u.val = z.val - y.val := pruferShift_mapDomain_succ (z.val - y.val)
        rw [h0, sub_zero, hps, hd_trans, trans_apply]
        refine congrArg (fun f : ℕ →₀ ZMod 2 ↦ f n) ?_
        dsimp only [a]
        abel
      have huy : u * LeftQuasigroup.ldiv ⟨0⟩ y = z := by
        ext n
        simp only [AffineLQ.val_mul, AffineLQ.val_ldiv, sub_zero, add_zero, oneSubEnd_pruferAut,
          AddEquiv.apply_symm_apply]
        have h0 : pruferShift (⟨0⟩ : PruferAffine).val = 0 := map_zero pruferShift
        have hps : pruferShift u.val = z.val - y.val := pruferShift_mapDomain_succ (z.val - y.val)
        rw [h0, sub_zero, hps, sub_add_cancel]
      rwa [hux, huy] at hm
    refine ⟨d, ⟨hd_dis, hd_act⟩, ?_⟩
    rw [hd_trans, trans_apply]
    ext n
    simp [a]
  · refine le_antisymm ?_ (admissible_le_disUpperCon_orbitCongruence N)
    intro g ⟨hg_dis, hg_act⟩
    obtain ⟨a, ha⟩ := (mem_dis_iff_trans g).mp hg_dis
    obtain ⟨h, hhN, h0⟩ := hg_act ⟨0⟩
    obtain ⟨b, hb⟩ := (mem_dis_iff_trans h).mp (N.le_dis hhN)
    have heq_ab : a = b := by
      have h1 := congrArg AffineLQ.val h0
      rw [ha, hb, trans_apply, trans_apply, zero_add, zero_add] at h1
      exact h1
    have hgh : g = h := Subtype.ext (by rw [ha, hb, heq_ab])
    rwa [hgh]

/-- `PruferAffine` is not superconnected: `{⟨0⟩, ⟨Finsupp.single 0 1⟩}` is a 2-element
projection subalgebra (`Galois_3.tex:1287`). -/
theorem not_isSuperconnected : ¬ IsSuperconnected PruferAffine := by
  intro hs
  let e₀ : PruferAffine := ⟨0⟩
  let e₁ : PruferAffine := ⟨Finsupp.single 0 1⟩
  have hshift1 : pruferShift e₁.val = 0 := pruferShift_single_zero 1
  have haut1 : pruferAut e₁.val = e₁.val := by
    simp only [pruferAut_apply, hshift1, add_zero]
  have haut_symm1 : pruferAut.symm e₁.val = e₁.val :=
    pruferAut.symm_apply_eq.mpr haut1.symm
  let S : Subalgebra PruferAffine :=
    { carrier := {e₀, e₁}
      mul_mem' := by
        rintro x y (rfl | rfl) (rfl | rfl)
        · exact Or.inl (isQuandle.2 e₀)
        · right
          ext n
          simp [e₀, AffineLQ.val_mul, haut1]
        · left
          ext n
          simp [e₀, AffineLQ.val_mul, oneSubEnd_pruferAut, hshift1]
        · exact Or.inr (isQuandle.2 e₁)
      ldiv_mem' := by
        rintro x y (rfl | rfl) (rfl | rfl)
        · left
          ext n
          simp [e₀, AffineLQ.val_ldiv]
        · right
          ext n
          simp [e₀, AffineLQ.val_ldiv, haut_symm1]
        · left
          ext n
          simp [e₀, AffineLQ.val_ldiv, oneSubEnd_pruferAut, hshift1]
        · right
          ext n
          simp [e₁, AffineLQ.val_ldiv, oneSubEnd_pruferAut, hshift1, haut_symm1] }
  have hc : IsConnected S := hs S
  rw [isConnected_iff] at hc
  obtain ⟨g, hg⟩ := hc ⟨e₀, Or.inl rfl⟩ ⟨e₁, Or.inr rfl⟩
  have htriv : ∀ u : lmlt S, u = 1 := by
    intro u
    induction u using lmlt_induction with
    | hgen a =>
      refine Subtype.ext (Equiv.Perm.ext fun b ↦ Subtype.ext ?_)
      change a.1 * b.1 = b.1
      rcases a.2 with ha | ha <;> rcases b.2 with hb | hb <;> rw [ha, hb]
      · exact isQuandle.2 e₀
      · ext n; simp [e₀, AffineLQ.val_mul, haut1]
      · ext n; simp [e₀, AffineLQ.val_mul, oneSubEnd_pruferAut, hshift1]
      · exact isQuandle.2 e₁
    | hone => rfl
    | hmul a b iha ihb => rw [iha, ihb, mul_one]
    | hinv a iha => rw [iha, inv_one]
  rw [htriv g] at hg
  have h01 := congrArg (fun x : S ↦ x.1.val 0) hg
  change (0 : ZMod 2) = (Finsupp.single (0 : ℕ) (1 : ZMod 2)) 0 at h01
  simp only [Finsupp.single_eq_same] at h01
  exact absurd h01 (by decide)

end PruferAffine

/-- Refutation of the remark in `Galois_3.tex:1287`: an affine quandle having CDOs need not be
superconnected, witnessed by `PruferAffine`. -/
theorem refuted_affine_cdos_imp_superconnected :
    ¬ ∀ (A : Type) [AddCommGroup A] (f : A ≃+ A),
      HasCDOs (AffineLQ A (oneSubEnd f) f 0) →
      IsSuperconnected (AffineLQ A (oneSubEnd f) f 0) :=
  fun h ↦ PruferAffine.not_isSuperconnected (h (ℕ →₀ ZMod 2) pruferAut PruferAffine.hasCDOs)

end PruferAffineSection

/-! ### Joint Non-Vacuity Witnesses -/

section NonVacuity

/-- Joint non-vacuity witness confirming all standing hypotheses of the counterexamples hold
simultaneously on the genuine non-degenerate carriers `AffZ2Shift`, `SmallQuandle8_1`, and
`PruferAffine`. -/
theorem nonvacuity_counterexamples :
    (Nonempty AffZ2Shift ∧ Nontrivial AffZ2Shift ∧ IsSimple AffZ2Shift) ∧
      (Nonempty Tet4 ∧ IsQuandle Tet4 ∧ IsSimple Tet4) ∧
      (Nonempty SmallQuandle8_1 ∧ IsQuandle SmallQuandle8_1 ∧
        IsNilpotentOfLength SmallQuandle8_1 2 ∧ HasCDOs SmallQuandle8_1) ∧
      (Nonempty PruferAffine ∧ IsQuandle PruferAffine ∧ HasCDOs PruferAffine) :=
  ⟨⟨⟨⟨0⟩⟩, AffZ2Shift.nontrivial, AffZ2Shift.isSimple⟩,
   ⟨Tet4.nonempty, Tet4.isQuandle, Tet4.isSimple⟩,
   ⟨inferInstance, SmallQuandle8_1.isQuandle, SmallQuandle8_1.isNilpotentOfLength_two,
     SmallQuandle8_1.hasCDOs⟩,
   ⟨⟨⟨0⟩⟩, PruferAffine.isQuandle, PruferAffine.hasCDOs⟩⟩

end NonVacuity

end Papers.arxiv_2311_14574
