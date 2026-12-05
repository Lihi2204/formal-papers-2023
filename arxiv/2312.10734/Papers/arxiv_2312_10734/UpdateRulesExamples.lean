module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Selman Ipek, Cihan Okay, "The degenerate
   vertices of the $2$-qubit $\Lambda$-polytope and their update rules", arXiv:2312.10734 (v1),
   https://arxiv.org/abs/2312.10734v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_10734.UpdateRules

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Hull
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Deterministic Update Rules, Explicit $A_0, \dots, A_3$ Updates, and Post-Measurement Hulls

Formalizes Section 6 update rules (`ClassInt-v32.tex`, 2200–2298), explicit $X \otimes I$ /
$X \otimes X$ updates of $A_0, \dots, A_3$, errata witnesses (lines 2257, 2291, 2296), and
general post-measurement $T_2$ cnc convex hull containment in $\Lambda_2$.
-/

public section

namespace Papers.arxiv_2312_10734

open scoped Matrix

@[simp] private lemma zmod2_val_zero : (0 : ZMod 2).val = 0 := rfl
@[simp] private lemma zmod2_val_one : (1 : ZMod 2).val = 1 := rfl
@[simp] private lemma zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := rfl
private lemma zmod2_swap4 {a b c d : ZMod 2} : a + b = c + d → a + d = c + b :=
  (by decide : ∀ a b c d : ZMod 2, a + b = c + d → a + d = c + b) a b c d
private lemma zmod2_add3_eq {x y z w : ZMod 2} : w = x + y + z → x + y = z + w :=
  (by decide : ∀ x y z w : ZMod 2, w = x + y + z → x + y = z + w) x y z w
private lemma zmod2_pair_eq' {x y z : ZMod 2} : x = y + z → z = x + y :=
  (by decide : ∀ x y z : ZMod 2, x = y + z → z = x + y) x y z
private lemma pauliIdx_add_self (a : PauliIdx) : a + a = 0 := CharTwo.add_self_eq_zero a
private lemma pauliIdx_add_cancel_left (a b : PauliIdx) : a + (a + b) = b := by
  rw [← add_assoc, pauliIdx_add_self, zero_add]
private lemma pauliPerp_add_self {a b : PauliIdx} (hb : b ∈ pauliPerp a) :
    a + b ∈ pauliPerp a := by
  simpa [mem_pauliPerp_iff, symplecticOmega_add_left, symplecticOmega_self] using hb
private lemma pauliBeta_add_left {a x : PauliIdx} (hω : symplecticOmega x a = 0) :
    pauliBeta a (a + x) = pauliBeta a x := by
  have hω' := symplecticOmega_symm x a ▸ hω
  have h := pauliBeta_cocycle (symplecticOmega_self a) hω' hω'
  rw [pauliBeta_self, CharTwo.add_self_eq_zero, pauliBeta_zero_left, zero_add] at h
  exact CharTwo.add_eq_zero.mp h.symm
private lemma expectationVecOfOp_smul_real (c : ℝ) (A : Qubit2Op) :
    expectationVecOfOp ((c : ℂ) • A) = c • expectationVecOfOp A := by
  ext a; simp [expectationVecOfOp_apply, Matrix.trace_smul]
private lemma expectationVecOfOp_pauliSubsetOp_apply {Γ : Finset PauliIdx} {χ : PauliIdx → ZMod 2}
    (a : NonZeroPauli) : expectationVecOfOp (pauliSubsetOp Γ χ) a =
      if a.1 ∈ Γ then (-1 : ℝ) ^ (χ a.1).val else 0 := by
  simp only [expectationVecOfOp_apply, pauliSubsetOp_def, smul_mul_assoc, Matrix.trace_smul,
    smul_eq_mul, Finset.sum_mul, Matrix.trace_sum, trace_pauli2Op_mul_pauli2Op, mul_ite,
    mul_zero, Finset.sum_ite_eq']
  split_ifs <;> [rcases zmod2_cases (χ a.1) with h | h <;> simp [h]; simp]
private lemma trace_sand_mul (P A B : Qubit2Op) :
    Matrix.trace ((P * A * P) * B) = Matrix.trace (A * (P * B * P)) := by
  rw [mul_assoc P A P, mul_assoc, Matrix.trace_mul_comm P]; simp only [mul_assoc]
private lemma isOutcomeAssignment_pauliPerp_of_cosets {a c c₁ c₂ : PauliIdx} (ha : a ≠ 0)
    (hperp : pauliPerp a = {0, a, c, a + c} ∪ {0, a, c₁, a + c₁} ∪ {0, a, c₂, a + c₂})
    {γ : PauliIdx → ZMod 2} (h0 : γ 0 = 0) (hc : γ a + γ c = pauliBeta a c + γ (a + c))
    (hc₁ : γ a + γ c₁ = pauliBeta a c₁ + γ (a + c₁))
    (hc₂ : γ a + γ c₂ = pauliBeta a c₂ + γ (a + c₂)) :
    IsOutcomeAssignment (pauliPerp a : Set PauliIdx) γ := by
  have hdec : ∀ u ∈ nonZeroPauliFinset, ∀ v ∈ pauliPerp u, ∀ w ∈ pauliPerp u,
      symplecticOmega v w = 0 → v = 0 ∨ w = 0 ∨ w = v ∨ v = u ∨ w = u ∨ w = u + v := by decide
  have hcos {y} (hy : γ a + γ y = pauliBeta a y + γ (a + y)) (hyp : y ∈ pauliPerp a) {x}
      (hm : x ∈ ({0, a, y, a + y} : Finset _)) : γ a + γ x = pauliBeta a x + γ (a + x) := by
    rcases (by simpa using hm : x = 0 ∨ x = a ∨ x = y ∨ x = a + y) with rfl | rfl | rfl | rfl <;>
      [simp [h0, pauliBeta_zero_right]; simp [pauliIdx_add_self, h0, pauliBeta_self,
      CharTwo.add_self_eq_zero]; exact hy; simpa [pauliIdx_add_cancel_left, pauliBeta_add_left
      ((mem_pauliPerp_iff a y).mp hyp)] using zmod2_swap4 hy]
  have ha_add (x) (hx : x ∈ pauliPerp a) : γ a + γ x = pauliBeta a x + γ (a + x) := by
    rw [hperp] at hx; simp only [Finset.mem_union] at hx
    rcases hx with (hx | hx) | hx <;> [exact hcos hc (by rw [hperp]; simp) hx;
      exact hcos hc₁ (by rw [hperp]; simp) hx; exact hcos hc₂ (by rw [hperp]; simp) hx]
  intro x hx y hy hω; rcases hdec a (mem_nonZeroPauliFinset_iff.mpr ha) x hx y hy hω with
    rfl | rfl | rfl | rfl | hy_a | rfl <;> [simp [h0, pauliBeta_zero_left];
    simp [h0, pauliBeta_zero_right];
    simp [pauliIdx_add_self, h0, pauliBeta_self, CharTwo.add_self_eq_zero]; exact ha_add y hy;
    (rw [hy_a, add_comm, pauliBeta_comm _ a, add_comm _ a]; exact ha_add x hx);
    (rw [add_left_comm, pauliIdx_add_self, add_zero, add_comm a x, pauliBeta_add_left (a := x)
      (x := a) (symplecticOmega_symm x a ▸ (mem_pauliPerp_iff a x).mp hx), pauliBeta_comm]
     exact zmod2_swap4 (add_comm (γ a) (γ x) ▸ add_comm a x ▸ ha_add x hx))]
private lemma perp_eight_toFinset {a c c₁ c₂ : PauliIdx}
    (hperp : pauliPerp a = {0, a, c, a + c} ∪ {0, a, c₁, a + c₁} ∪ {0, a, c₂, a + c₂}) :
    ([0, a, c, a + c, c₁, a + c₁, c₂, a + c₂] : List PauliIdx).toFinset = pauliPerp a := by
  rw [hperp]; ext x; simp; tauto
private lemma perp_eight_nodup {a c c₁ c₂ : PauliIdx} (ha : a ≠ 0)
    (hperp : pauliPerp a = {0, a, c, a + c} ∪ {0, a, c₁, a + c₁} ∪ {0, a, c₂, a + c₂}) :
    ([0, a, c, a + c, c₁, a + c₁, c₂, a + c₂] : List PauliIdx).Nodup :=
  List.dedup_eq_self.mp ((List.dedup_sublist _).eq_of_length (by
    rw [← List.card_toFinset, perp_eight_toFinset hperp, card_pauliPerp ha]; rfl))
private lemma perp_eight_c2_ne {a c c₁ c₂ : PauliIdx} (ha : a ≠ 0)
    (hperp : pauliPerp a = {0, a, c, a + c} ∪ {0, a, c₁, a + c₁} ∪ {0, a, c₂, a + c₂}) :
    0 ≠ c₂ ∧ 0 ≠ a + c₂ ∧ a ≠ c₂ ∧ a ≠ a + c₂ ∧ a ≠ c₁ ∧ c ≠ c₂ ∧ c ≠ a + c₂ ∧ a + c ≠ c₂ ∧
      a + c ≠ a + c₂ ∧ c₁ ≠ c₂ ∧ c₁ ≠ a + c₂ ∧ a + c₁ ≠ c₂ ∧ a + c₁ ≠ a + c₂ ∧ c₂ ≠ a + c₂ := by
  have h := perp_eight_nodup ha hperp; simp only [List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true] at h; tauto
private lemma nonLocal_add_local_perp {a c : PauliIdx} (ha : IsNonLocalPauli a)
    (hc : c ∈ localPauliFinset) (hω : symplecticOmega a c = 0) :
    a + c ∈ localPauliFinset ∧ pauliBeta a c = 0 := (by decide : ∀ u ∈ nonLocalPauliFinset,
  ∀ v ∈ localPauliFinset, symplecticOmega u v = 0 → u + v ∈ localPauliFinset ∧ pauliBeta u v = 0)
  a (mem_nonLocalPauliFinset_iff.mpr ha) c hc hω
private lemma nonLocal_add_nonLocal {a b : PauliIdx} (ha : IsNonLocalPauli a)
    (hb : b ∈ nonLocalPauliFinset) (hne : b ≠ a) (hω : symplecticOmega a b = 0) :
    IsNonLocalPauli (a + b) := mem_nonLocalPauliFinset_iff.mp ((by decide : ∀ u ∈
  nonLocalPauliFinset, ∀ v ∈ nonLocalPauliFinset, v ≠ u → symplecticOmega u v = 0 →
  u + v ∈ nonLocalPauliFinset) a (mem_nonLocalPauliFinset_iff.mpr ha) b hb hne hω)
private lemma det_nonLocal_add_local {ξ : PauliIdx → ZMod 2} (hξ : IsDetAssignment ξ)
    {a c : PauliIdx} (ha : IsNonLocalPauli a) (hc : c ∈ localPauliFinset)
    (hωc : symplecticOmega a c = 0) : ξ (a + c) = ξ a + ξ c := by
  have hsum := ((isDetAssignment_iff ξ).mp hξ).2 c hc (a + c)
    (nonLocal_add_local_perp ha hc hωc).1 (by rw [symplecticOmega_add_right,
      symplecticOmega_symm c a, hωc, symplecticOmega_self, add_zero])
  rw [add_left_comm, pauliIdx_add_self, add_zero] at hsum; exact zmod2_pair_eq' hsum

/-! ### 1. Non-Local Parity and Deterministic Update Lemmas -/

/-- Parity predicate on $E^{\mathrm{nl}}$ (`t = 0` even, `t = 1` odd). -/
def IsNonLocalParity (ξ : PauliIdx → ZMod 2) (t : ZMod 2) : Prop :=
  if t = 0 then IsEvenOn (nonLocalPauliFinset : Set PauliIdx) ξ
  else IsOddOn (nonLocalPauliFinset : Set PauliIdx) ξ
/-- Equivalence characterizing `IsNonLocalParity`. -/
lemma isNonLocalParity_iff (ξ : PauliIdx → ZMod 2) (t : ZMod 2) : IsNonLocalParity ξ t ↔
    if t = 0 then IsEvenOn (nonLocalPauliFinset : Set PauliIdx) ξ
    else IsOddOn (nonLocalPauliFinset : Set PauliIdx) ξ := by exact Iff.rfl
/-- Additive parity relation on commuting triples $a, b, a + b \in E^{\mathrm{nl}}$. -/
lemma IsNonLocalParity.nonLocal_add {ξ : PauliIdx → ZMod 2} {t : ZMod 2}
    (ht : IsNonLocalParity ξ t) {a b : PauliIdx} (ha : IsNonLocalPauli a)
    (hb : IsNonLocalPauli b) (hab : IsNonLocalPauli (a + b)) (hω : symplecticOmega a b = 0) :
    ξ (a + b) = ξ a + ξ b + t := by
  rw [isNonLocalParity_iff] at ht; rcases zmod2_cases t with rfl | rfl <;>
    simp only [↓reduceIte, one_ne_zero, isEvenOn_iff, isOddOn_iff, Finset.mem_coe,
      mem_nonLocalPauliFinset_iff] at ht <;> simp [ht.2 a ha b hb hab hω]

/-- Local Pauli measurement update rule (Lemma 6.1): for $a \in E^{\mathrm{loc}}$,
$\Pi_a^r D^\xi \Pi_a^r = A_{\langle a \rangle^\perp}^\xi$ when $\xi(a) = r$, else $0$. -/
theorem pauliMeasProj_mul_detOp_of_isLocalPauli {a : PauliIdx} (ha : IsLocalPauli a) (r : ZMod 2)
    {ξ : PauliIdx → ZMod 2} (hξ : IsDetAssignment ξ) : pauliMeasProj a r * detOp ξ *
      pauliMeasProj a r = if ξ a = r then pauliSubsetOp (pauliPerp a) ξ else 0 := by
  obtain ⟨_, _, _, _, _, _, _, hβ⟩ := pauliPerp_local_decomp ha
  have hξe := (isEvenOn_iff _ _).mp
    (isEvenOn_and_isOutcomeAssignment_pauliPerp_of_isLocalPauli ha hξ).1
  have hap : a ∈ pauliPerp a := (mem_pauliPerp_iff a a).mpr (symplecticOmega_self a)
  rw [pauliMeasProj_mul_detOp_mul, pauliSubsetOp_def, mul_smul_comm, smul_mul_assoc,
    Finset.mul_sum, Finset.sum_mul, Finset.sum_congr rfl fun b hb => by
      have hω := (mem_pauliPerp_iff a b).mp hb
      rw [mul_smul_comm, smul_mul_assoc, pauliMeasProj_sandwich_comm hω r, hβ b hb a hap hω,
        add_zero, smul_comm, smul_add, smul_smul, ← neg_one_pow_zmod2_add],
    ← Finset.smul_sum, Finset.sum_add_distrib, show (∑ b ∈ pauliPerp a, (-1 : ℂ) ^
        (ξ b + r).val • pauli2Op (a + b)) = (-1 : ℂ) ^ (ξ a + r).val •
        ∑ b ∈ pauliPerp a, (-1 : ℂ) ^ (ξ b).val • pauli2Op b by
      rw [Finset.smul_sum]; refine Finset.sum_bij (fun b _ => a + b) (fun _ => pauliPerp_add_self)
        (fun _ _ _ _ => add_left_cancel) (fun y hy => ⟨a + y, pauliPerp_add_self hy,
        pauliIdx_add_cancel_left a y⟩) fun b hb => ?_
      have hξb := hξe.2 a hap (a + b) (pauliPerp_add_self hb) (by rwa [pauliIdx_add_cancel_left])
        (symplecticOmega_symm _ _ ▸ (mem_pauliPerp_iff a _).mp (pauliPerp_add_self hb))
      rw [pauliIdx_add_cancel_left] at hξb; rw [hξb, smul_smul, ← neg_one_pow_zmod2_add,
        add_right_comm]]
  rcases zmod2_cases (ξ a) with hx | hx <;> rcases zmod2_cases r with rfl | rfl <;>
    simp [hx] <;> module

/-- Extension $\gamma_i$ on $\langle a \rangle^\perp$: matches $\xi$ away from $\{c_2, a + c_2\}$
with $\gamma_i(c_2) = i$ and $\gamma_i(a + c_2) = i + \xi(a) + \beta(a, c_2)$. -/
def nonLocalUpdateGamma (a c₂ : PauliIdx) (ξ : PauliIdx → ZMod 2) (i : ZMod 2) :
    PauliIdx → ZMod 2 := fun x =>
  if x = c₂ then i else if x = a + c₂ then i + ξ a + pauliBeta a c₂ else ξ x
/-- Definitional expansion of `nonLocalUpdateGamma`. -/
lemma nonLocalUpdateGamma_def (a c₂ : PauliIdx) (ξ : PauliIdx → ZMod 2) (i : ZMod 2) :
    nonLocalUpdateGamma a c₂ ξ i = fun x =>
      if x = c₂ then i else if x = a + c₂ then i + ξ a + pauliBeta a c₂ else ξ x := by rfl
/-- Pointwise evaluation of `nonLocalUpdateGamma`. -/
@[simp] lemma nonLocalUpdateGamma_apply (a c₂ : PauliIdx) (ξ : PauliIdx → ZMod 2) (i : ZMod 2)
    (x : PauliIdx) : nonLocalUpdateGamma a c₂ ξ i x =
      if x = c₂ then i else if x = a + c₂ then i + ξ a + pauliBeta a c₂ else ξ x := by rfl

/-- Existence of a decomposition triple `(c, c₁, c₂)` of `pauliPerp a` tailored to any non-local
parity `t : ZMod 2` with `pauliBeta a c₁ = t`. -/
lemma pauliPerp_nonLocal_decomp_with_parity {a : PauliIdx} (ha : IsNonLocalPauli a) (t : ZMod 2) :
    ∃ c c₁ c₂ : PauliIdx, c ∈ localPauliFinset ∧ c₁ ∈ nonLocalPauliFinset ∧
      c₂ ∈ nonLocalPauliFinset ∧ symplecticOmega a c = 0 ∧ symplecticOmega a c₁ = 0 ∧
      symplecticOmega a c₂ = 0 ∧ pauliBeta a c = 0 ∧ pauliBeta a c₁ + pauliBeta a c₂ = 1 ∧
      pauliBeta a c₁ = t ∧
      pauliPerp a = {0, a, c, a + c} ∪ {0, a, c₁, a + c₁} ∪ {0, a, c₂, a + c₂} := by
  obtain ⟨c, c₁, c₂, hc, hc₁, hc₂, hωc, hω₁, hω₂, hβc, hβ₁₂, hperp, _⟩ :=
    pauliPerp_nonLocal_decomp ha; by_cases h : pauliBeta a c₁ = t
  · exact ⟨c, c₁, c₂, hc, hc₁, hc₂, hωc, hω₁, hω₂, hβc, hβ₁₂, h, hperp⟩
  · refine ⟨c, c₂, c₁, hc, hc₂, hc₁, hωc, hω₂, hω₁, hβc, add_comm (pauliBeta a c₁) _ ▸ hβ₁₂,
      (by decide : ∀ x y z : ZMod 2, x + y = 1 → x ≠ z → y = z) _ _ _ hβ₁₂ h,
      by rw [hperp]; ext x; simp; tauto⟩

/-- `nonLocalUpdateGamma a c₂ ξ i` is an outcome assignment on `pauliPerp a`. -/
lemma isOutcomeAssignment_nonLocalUpdateGamma {a : PauliIdx} (ha : IsNonLocalPauli a)
    {ξ : PauliIdx → ZMod 2} (hξ : IsDetAssignment ξ) {t : ZMod 2} (ht : IsNonLocalParity ξ t)
    {c c₁ c₂ : PauliIdx} (hc : c ∈ localPauliFinset) (hc₁ : c₁ ∈ nonLocalPauliFinset)
    (_hc₂ : c₂ ∈ nonLocalPauliFinset) (hωc : symplecticOmega a c = 0)
    (hω₁ : symplecticOmega a c₁ = 0) (_hω₂ : symplecticOmega a c₂ = 0) (hβ₁ : pauliBeta a c₁ = t)
    (hperp : pauliPerp a = {0, a, c, a + c} ∪ {0, a, c₁, a + c₁} ∪ {0, a, c₂, a + c₂})
    (i : ZMod 2) :
    IsOutcomeAssignment (pauliPerp a : Set PauliIdx) (nonLocalUpdateGamma a c₂ ξ i) := by
  obtain ⟨h06, h07, h16, h17, h14, h26, h27, h36, h37, h46, h47, h56, h57, h67⟩ :=
    perp_eight_c2_ne ha.ne_zero hperp
  refine isOutcomeAssignment_pauliPerp_of_cosets ha.ne_zero hperp
    (by simp [h06, h07, ((isDetAssignment_iff ξ).mp hξ).1])
    (by simp [h16, h17, h26, h27, h36, h37, (nonLocal_add_local_perp ha hc hωc).2,
      det_nonLocal_add_local hξ ha hc hωc])
    (by simp only [nonLocalUpdateGamma_apply, h16, h17, h46, h47, h56, h57, ↓reduceIte]
        exact zmod2_add3_eq (hβ₁ ▸ ht.nonLocal_add ha (mem_nonLocalPauliFinset_iff.mp hc₁)
          (nonLocal_add_nonLocal ha hc₁ h14.symm hω₁) hω₁))
    (by simp only [nonLocalUpdateGamma_apply, h16, h17, h67.symm, ↓reduceIte]
        exact zmod2_add3_eq (add_comm i (ξ a) ▸ rfl))

/-- Each post-measurement extension `nonLocalUpdateGamma a c₂ ξ i` yields a $T_2$ cnc extreme
point of $\Lambda_2$. -/
lemma expectationVecOfOp_nonLocalUpdateGamma_mem_extremePoints {a : PauliIdx}
    (ha : IsNonLocalPauli a) {ξ : PauliIdx → ZMod 2} (hξ : IsDetAssignment ξ) {t : ZMod 2}
    (ht : IsNonLocalParity ξ t) {c c₁ c₂ : PauliIdx} (hc : c ∈ localPauliFinset)
    (hc₁ : c₁ ∈ nonLocalPauliFinset) (hc₂ : c₂ ∈ nonLocalPauliFinset)
    (hωc : symplecticOmega a c = 0)
    (hω₁ : symplecticOmega a c₁ = 0) (hω₂ : symplecticOmega a c₂ = 0) (hβ₁ : pauliBeta a c₁ = t)
    (hperp : pauliPerp a = {0, a, c, a + c} ∪ {0, a, c₁, a + c₁} ∪ {0, a, c₂, a + c₂})
    (i : ZMod 2) : expectationVecOfOp (pauliSubsetOp (pauliPerp a)
      (nonLocalUpdateGamma a c₂ ξ i)) ∈ lambda2Set.extremePoints ℝ :=
  expectationVecOfOp_pauliSubsetOp_pauliPerp_mem_extremePoints ha.ne_zero
    (isOutcomeAssignment_nonLocalUpdateGamma ha hξ ht hc hc₁ hc₂ hωc hω₁ hω₂ hβ₁ hperp i)

private lemma sandwich_pair_comm {a x : PauliIdx} (hω : symplecticOmega a x = 0)
    (r u v : ZMod 2) : pauliMeasProj a r * ((-1 : ℂ) ^ u.val • pauli2Op x) * pauliMeasProj a r
      + pauliMeasProj a r * ((-1 : ℂ) ^ v.val • pauli2Op (a + x)) * pauliMeasProj a r =
      if v = u + r + pauliBeta a x then
        (-1 : ℂ) ^ u.val • pauli2Op x + (-1 : ℂ) ^ v.val • pauli2Op (a + x) else 0 := by
  have hωxa := symplecticOmega_symm a x ▸ hω; have hωax : symplecticOmega (a + x) a = 0 := by
    rw [symplecticOmega_add_left, symplecticOmega_self, zero_add]; exact hωxa
  rw [mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
    pauliMeasProj_sandwich_comm hωxa r, pauliMeasProj_sandwich_comm hωax r, pauliBeta_comm x a,
    pauliBeta_comm (a + x) a, pauliBeta_add_left hωxa, pauliIdx_add_cancel_left,
    smul_comm ((-1 : ℂ) ^ u.val), smul_comm ((-1 : ℂ) ^ v.val), ← smul_add, add_assoc]
  rcases zmod2_cases u with rfl | rfl <;> rcases zmod2_cases v with rfl | rfl <;>
    rcases zmod2_cases r with rfl | rfl <;>
    rcases zmod2_cases (pauliBeta a x) with hβ | hβ <;> simp [hβ] <;> module

/-- Non-local measurement update (Lemma 6.2): for $a \in E^{\mathrm{nl}}$ and $D^\xi$ of
parity $t$ with $\langle a \rangle^\perp = \langle a,c \rangle \cup \langle a,c_1 \rangle
\cup \langle a,c_2 \rangle$, $\beta(a, c_1) = t$: $\frac{1}{2}(A^{\gamma_0} + A^{\gamma_1})$
if $\xi(a) = r$, else $\frac{1}{4}((-1)^{\xi(c_2)} T_{c_2} + (-1)^{\xi(a+c_2)} T_{a+c_2})$. -/
theorem pauliMeasProj_mul_detOp_of_isNonLocalPauli {a : PauliIdx} (ha : IsNonLocalPauli a)
    (r : ZMod 2) {ξ : PauliIdx → ZMod 2} (hξ : IsDetAssignment ξ) {t : ZMod 2}
    (ht : IsNonLocalParity ξ t) {c c₁ c₂ : PauliIdx} (hc : c ∈ localPauliFinset)
    (hc₁ : c₁ ∈ nonLocalPauliFinset) (hc₂ : c₂ ∈ nonLocalPauliFinset)
    (hωc : symplecticOmega a c = 0)
    (hω₁ : symplecticOmega a c₁ = 0) (hω₂ : symplecticOmega a c₂ = 0) (hβ₁ : pauliBeta a c₁ = t)
    (hperp : pauliPerp a = {0, a, c, a + c} ∪ {0, a, c₁, a + c₁} ∪ {0, a, c₂, a + c₂}) :
    pauliMeasProj a r * detOp ξ * pauliMeasProj a r = if ξ a = r then (1 / 2 : ℂ) •
      (pauliSubsetOp (pauliPerp a) (nonLocalUpdateGamma a c₂ ξ 0) + pauliSubsetOp (pauliPerp a)
        (nonLocalUpdateGamma a c₂ ξ 1)) else (1 / 4 : ℂ) • ((-1 : ℂ) ^ (ξ c₂).val •
        pauli2Op c₂ + (-1 : ℂ) ^ (ξ (a + c₂)).val • pauli2Op (a + c₂)) := by
  obtain ⟨h06, h07, h16, h17, h14, h26, h27, h36, h37, h46, h47, h56, h57, h67⟩ :=
    perp_eight_c2_ne ha.ne_zero hperp
  have hξ0 := ((isDetAssignment_iff ξ).mp hξ).1; have hβc := (nonLocal_add_local_perp ha hc hωc).2
  have hβ₂ : pauliBeta a c₂ = t + 1 := add_comm 1 t ▸ zmod2_pair_eq' (hβ₁ ▸ (by decide :
    ∀ u ∈ nonLocalPauliFinset, ∀ v ∈ nonLocalPauliFinset, ∀ w ∈ nonLocalPauliFinset,
    symplecticOmega u v = 0 → symplecticOmega u w = 0 → v ≠ u → w ≠ u → w ≠ v → w ≠ u + v →
    pauliBeta u v + pauliBeta u w = 1) a (mem_nonLocalPauliFinset_iff.mpr ha) c₁ hc₁ c₂ hc₂
    hω₁ hω₂ h14.symm h16.symm h46.symm h56.symm).symm
  have hξ_c := det_nonLocal_add_local hξ ha hc hωc
  have hξ_c₁ := ht.nonLocal_add ha (mem_nonLocalPauliFinset_iff.mp hc₁)
    (nonLocal_add_nonLocal ha hc₁ h14.symm hω₁) hω₁
  have hξ_c₂ := ht.nonLocal_add ha (mem_nonLocalPauliFinset_iff.mp hc₂)
    (nonLocal_add_nonLocal ha hc₂ h16.symm hω₂) hω₂
  have hsum8 (f : PauliIdx → Qubit2Op) : ∑ b ∈ pauliPerp a, f b =
      (f 0 + f a) + (f c + f (a + c)) + (f c₁ + f (a + c₁)) + (f c₂ + f (a + c₂)) := by
    rw [← perp_eight_toFinset hperp, List.sum_toFinset f (perp_eight_nodup ha.ne_zero hperp)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]; ac_rfl
  have h0a := sandwich_pair_comm (a := a) (x := 0)
    ((by decide : ∀ u : PauliIdx, symplecticOmega u 0 = 0) a) r (ξ 0) (ξ a)
  simp only [add_zero, pauliBeta_zero_right] at h0a
  rw [pauliMeasProj_mul_detOp_mul, pauliSubsetOp_def, mul_smul_comm, smul_mul_assoc,
    Finset.mul_sum, Finset.sum_mul, hsum8, h0a, sandwich_pair_comm hωc r (ξ c) (ξ (a + c)),
    sandwich_pair_comm hω₁ r (ξ c₁) (ξ (a + c₁)), sandwich_pair_comm hω₂ r (ξ c₂) (ξ (a + c₂))]
  by_cases hxr : ξ a = r
  · simp only [hxr, hξ_c, hξ_c₁, hξ_c₂, hβc, hβ₁, hβ₂, add_zero, add_comm r (ξ c),
      add_comm r (ξ c₁), (by decide : ∀ r x t : ZMod 2, r + x + t ≠ x + r + (t + 1)) r (ξ c₂) t,
      ↓reduceIte, pauliSubsetOp_def, hsum8, nonLocalUpdateGamma_apply, h06, h07, h16, h17, h26,
      h27, h36, h37, h46, h47, h56, h57, h67.symm, hξ0, zmod2_val_zero, pow_zero, one_smul,
      zmod2_val_one, pow_one, zero_add, add_assoc (1 : ZMod 2)]
    rcases zmod2_cases (r + (t + 1)) with h | h <;> simp [h] <;> module
  · rw [hξ_c, hξ_c₁, hξ_c₂, (by decide : ∀ u v : ZMod 2, u ≠ v → u = v + 1) _ _ hxr, hβc, hβ₁,
      hβ₂]
    have hneq := (by decide : ∀ r t u v w : ZMod 2, r + 1 + u ≠ u + r ∧
      r + 1 + v + t ≠ v + r + t ∧ r + 1 + w + t = w + r + (t + 1)) r t (ξ c) (ξ c₁) (ξ c₂)
    simp [hneq.1, hneq.2.1, hneq.2.2, hξ0]

/-! ### 2. Operators $A_0, A_1, A_2, A_3$ and Table 5 Decomposition -/

/-- Hermitian operators $A_0, A_1, A_2, A_3$ corresponding to $\tilde u_0, \dots, \tilde u_3$. -/
noncomputable def AOp (i : Fin 4) : Qubit2Op := opOfExpectationVec (lambda2RepT (liftTargetIdx i))
/-- Definitional expansion of `AOp`. -/
lemma AOp_def (i : Fin 4) : AOp i = opOfExpectationVec (lambda2RepT (liftTargetIdx i)) := by rfl
/-- `AOp i` is Hermitian. -/
lemma AOp_isHermitian (i : Fin 4) : (AOp i).IsHermitian := opOfExpectationVec_isHermitian _
/-- `AOp i` has trace $1$. -/
lemma trace_AOp (i : Fin 4) : Matrix.trace (AOp i) = 1 := trace_opOfExpectationVec _
/-- Deterministic Pauli assignment $\xi_i^{(k)} : E \to \mathbb{Z}_2$ of Table 5($i$) col `k`. -/
def table5LiftBitAssign (i : Fin 4) (k : Fin (table5ColCount i)) : PauliIdx → ZMod 2 :=
  bitAssignOfVec6 (table5LiftBitVec i k)
/-- Definitional expansion of `table5LiftBitAssign`. -/
lemma table5LiftBitAssign_def (i : Fin 4) (k : Fin (table5ColCount i)) :
    table5LiftBitAssign i k = bitAssignOfVec6 (table5LiftBitVec i k) := by rfl
/-- Every Table 5 assignment `table5LiftBitAssign i k` is a deterministic assignment. -/
lemma isDetAssignment_table5LiftBitAssign (i : Fin 4) (k : Fin (table5ColCount i)) :
    IsDetAssignment (table5LiftBitAssign i k) := by
  rw [table5LiftBitAssign_def, bitAssignOfVec6_def]; exact isDetAssignment_bitAssignOfBits _ _
/-- Non-local parity bits of the columns of Table 5(a)–(d). -/
@[expose] def table5LiftParity : (i : Fin 4) → Fin (table5ColCount i) → ZMod 2
  | 0 => ![0, 0, 1, 1] | 1 => ![1, 1, 1, 1] | 2 => ![1, 1, 1, 1] | 3 => ![0, 0, 1, 1, 1, 1]
/-- Each `table5LiftBitAssign i k` has non-local parity `table5LiftParity i k`. -/
lemma isNonLocalParity_table5LiftBitAssign (i : Fin 4) (k : Fin (table5ColCount i)) :
    IsNonLocalParity (table5LiftBitAssign i k) (table5LiftParity i k) := by
  have hsum : ∑ m : Fin 6, table5LiftBitVec i k m = table5LiftParity i k := by
    fin_cases i <;> fin_cases k <;> simp [Fin.sum_univ_six, table5LiftParity]
  rw [isNonLocalParity_iff]; rcases zmod2_cases (table5LiftParity i k) with hp | hp <;>
    simp only [hp, ↓reduceIte, one_ne_zero, isEvenOn_iff, isOddOn_iff, Finset.mem_coe] <;>
    refine ⟨fun b hb h0 => absurd h0 (mem_nonLocalPauliFinset_iff.mp hb).ne_zero,
      fun _ ha _ hb hab _ => ?_⟩ <;>
    simp [table5LiftBitAssign_def, bitAssignOfVec6_nonLocal_add _ ha hb hab, hsum, hp]

/-- Table 5 deterministic decomposition: $A_i = \frac{1}{\kappa_i^+} \sum_k D^{\xi_i^{(k)}}$. -/
theorem AOp_eq_uniformMix_table5LiftCols (i : Fin 4) : AOp i = ((table5ColCount i : ℂ)⁻¹) •
    ∑ k : Fin (table5ColCount i), detOp (table5LiftBitAssign i k) := by
  have hdet (k) : detOp (table5LiftBitAssign i k) = opOfExpectationVec (table5LiftCols i k) := by
    rw [detOp_eq_opOfExpectationVec_detVertex ((isDetAssignment_iff _).mp
      (isDetAssignment_table5LiftBitAssign i k)).1, table5LiftCols_def, detVertexOfVec6_def,
      detVertexOfBits_def, table5LiftBitAssign_def, bitAssignOfVec6_def]
  have hsum : expectationVecOfOp (∑ k, opOfExpectationVec (table5LiftCols i k)) =
      ∑ k, table5LiftCols i k := by
    ext a; simp only [expectationVecOfOp_apply, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum,
      Finset.sum_apply]
    simp_rw [← expectationVecOfOp_apply, expectationVecOfOp_opOfExpectationVec]
  simp_rw [hdet]
  refine (opOfExpectationVec_expectationVecOfOp (AOp_isHermitian i) (trace_AOp i)).symm.trans
    ((congrArg opOfExpectationVec ?_).trans (opOfExpectationVec_expectationVecOfOp ?_ ?_))
  · rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, expectationVecOfOp_smul_real, hsum,
      uniformMix_table5LiftCols i, AOp_def, expectationVecOfOp_opOfExpectationVec]
  · simp [Matrix.IsHermitian, Matrix.conjTranspose_sum, (opOfExpectationVec_isHermitian _).eq]
  · simp [Matrix.trace_smul, Matrix.trace_sum, trace_opOfExpectationVec,
      inv_mul_cancel₀ (show (table5ColCount i : ℂ) ≠ 0 by fin_cases i <;> norm_num)]

/-! ### 3. Explicit $X \otimes I$ and $X \otimes X$ Updates and Section 6 Errata -/

private lemma table5LiftBitAssign_eval (i : Fin 4) (k : Fin (table5ColCount i)) (a : PauliIdx) :
    table5LiftBitAssign i k a = extSingleBits (fun m => table5LiftBitVec i k (Fin.castAdd 3 m))
      a.1 + extSingleBits (fun n => table5LiftBitVec i k (Fin.natAdd 3 n)) a.2 := by
  rw [table5LiftBitAssign_def, bitAssignOfVec6_def, bitAssignOfBits_apply]
private lemma measProj_AOp_mul (a : PauliIdx) (r : ZMod 2) (i : Fin 4) :
    pauliMeasProj a r * AOp i * pauliMeasProj a r = ((table5ColCount i : ℂ)⁻¹) • ∑ k,
      pauliMeasProj a r * detOp (table5LiftBitAssign i k) * pauliMeasProj a r := by
  rw [AOp_eq_uniformMix_table5LiftCols i, mul_smul_comm, smul_mul_assoc, Finset.mul_sum,
    Finset.sum_mul]

/-- Explicit local Pauli measurement updates $\Pi_{X \otimes I}^0 A_i \Pi_{X \otimes I}^0$ for
$i = 0, 1, 2, 3$ (with the corrected $1/6$ coefficient for $i = 3$). -/
theorem AOp_localUpdate_XI :
    pauliMeasProj idxXI 0 * AOp 0 * pauliMeasProj idxXI 0 =
      (1 / 4 : ℂ) • pauliSubsetOp (pauliPerp idxXI) (table5LiftBitAssign 0 2) ∧
    pauliMeasProj idxXI 0 * AOp 1 * pauliMeasProj idxXI 0 =
      (1 / 4 : ℂ) • pauliSubsetOp (pauliPerp idxXI) (table5LiftBitAssign 1 2) ∧
    pauliMeasProj idxXI 0 * AOp 2 * pauliMeasProj idxXI 0 =
      (1 / 4 : ℂ) • pauliSubsetOp (pauliPerp idxXI) (table5LiftBitAssign 2 0) ∧
    pauliMeasProj idxXI 0 * AOp 3 * pauliMeasProj idxXI 0 = (1 / 6 : ℂ) •
      (pauliSubsetOp (pauliPerp idxXI) (table5LiftBitAssign 3 0) +
        pauliSubsetOp (pauliPerp idxXI) (table5LiftBitAssign 3 2)) := by
  have hval (i) (k : Fin (table5ColCount i)) := pauliMeasProj_mul_detOp_of_isLocalPauli
    (a := idxXI) pXI.2 0 (isDetAssignment_table5LiftBitAssign i k)
  have hc : table5ColCount 0 = 4 ∧ table5ColCount 1 = 4 ∧ table5ColCount 2 = 4 ∧
      table5ColCount 3 = 6 := ⟨rfl, rfl, rfl, rfl⟩
  have hb : (∀ k : Fin 4, table5LiftBitAssign 0 k idxXI = 0 ↔ k = 2) ∧
      (∀ k : Fin 4, table5LiftBitAssign 1 k idxXI = 0 ↔ k = 2) ∧
      (∀ k : Fin 4, table5LiftBitAssign 2 k idxXI = 0 ↔ k = 0) ∧
      (∀ k : Fin 6, table5LiftBitAssign 3 k idxXI = 0 ↔ k = 0 ∨ k = 2) := by
    refine ⟨fun k => ?_, fun k => ?_, fun k => ?_, fun k => ?_⟩ <;> fin_cases k <;>
      simp [table5LiftBitAssign_eval, show idxXI = ((0, 1), (0, 0)) from rfl]
  exact ⟨by simp [measProj_AOp_mul, hval, hb.1, hc.1], by simp [measProj_AOp_mul, hval, hb.2.1,
    hc.2.1], by simp [measProj_AOp_mul, hval, hb.2.2.1, hc.2.2.1],
    by rw [measProj_AOp_mul, Fin.sum_univ_six]; simp [hval, hb.2.2.2, hc.2.2.2]⟩

/-- Erratum witness for the printed $i = 3$ $X \otimes I$ update: $\frac{1}{4}$ yields trace
$1/2 \ne 1/3$. -/
theorem AOp_localUpdate_XI_erratum_three :
    pauliMeasProj idxXI 0 * AOp 3 * pauliMeasProj idxXI 0 ≠ (1 / 4 : ℂ) •
      (pauliSubsetOp (pauliPerp idxXI) (table5LiftBitAssign 3 0) +
        pauliSubsetOp (pauliPerp idxXI) (table5LiftBitAssign 3 2)) := by
  intro heq; rw [AOp_localUpdate_XI.2.2.2] at heq; have htr := congrArg Matrix.trace heq
  have h03 (k) := ((isDetAssignment_iff _).mp (isDetAssignment_table5LiftBitAssign 3 k)).1
  simp only [Matrix.trace_smul, smul_eq_mul, Matrix.trace_add, trace_pauliSubsetOp,
    (by decide : (0 : PauliIdx) ∈ pauliPerp idxXI), ↓reduceIte, h03, zmod2_val_zero, pow_zero]
    at htr; norm_num at htr

/-- Parity-selected coset generator $c_2 \in \{Y \otimes Y, Y \otimes Z\}$ for the
$X \otimes X$ update of column `(i, k)` of Table 5. -/
@[expose] def xxUpdateC2 (i : Fin 4) (k : Fin (table5ColCount i)) : PauliIdx :=
  if table5LiftParity i k = 0 then idxYY else idxYZ
/-- Definitional expansion of `xxUpdateC2`. -/
lemma xxUpdateC2_def (i : Fin 4) (k : Fin (table5ColCount i)) :
    xxUpdateC2 i k = if table5LiftParity i k = 0 then idxYY else idxYZ := by rfl

private lemma combine_nonLocalUpdate_pair {a c₂ : PauliIdx} (ha : a ≠ 0)
    (hc₂ : c₂ ∈ pauliPerp a) {ξ : PauliIdx → ZMod 2} (hξa : ξ a = 0)
    {s : ℂ} (hs : s = (-1 : ℂ) ^ (1 + pauliBeta a c₂).val) :
    (1 / 2 : ℂ) • (pauliSubsetOp (pauliPerp a) (nonLocalUpdateGamma a c₂ ξ 0) +
      pauliSubsetOp (pauliPerp a) (nonLocalUpdateGamma a c₂ ξ 1)) + (1 / 4 : ℂ) •
      ((-1 : ℂ) • pauli2Op c₂ + s • pauli2Op (a + c₂)) =
      pauliSubsetOp (pauliPerp a) (nonLocalUpdateGamma a c₂ ξ 1) := by
  have hc₂_ne : c₂ ≠ a + c₂ := fun h => ha (add_right_cancel (h.symm.trans (zero_add c₂).symm))
  have hpt {x} (hx : x ∈ pauliPerp a) (c : ℂ) :
      c • pauli2Op x = ∑ b ∈ pauliPerp a, if b = x then c • pauli2Op b else 0 := by simp [hx]
  simp only [pauliSubsetOp_def]; rw [← smul_add, smul_smul, mul_comm (1 / 2 : ℂ), ← smul_smul,
    ← smul_add]; congr 1
  rw [hpt hc₂, hpt (pauliPerp_add_self hc₂), ← Finset.sum_add_distrib, Finset.smul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb1 : b = c₂; · subst hb1; simp [hc₂_ne]
  by_cases hb2 : b = a + c₂
  · subst hb2; rcases zmod2_cases (pauliBeta a c₂) with hβ | hβ <;> simp [hb1, hξa, hs, hβ]
  · simp only [nonLocalUpdateGamma_apply, hb1, hb2, ↓reduceIte, ← two_smul ℂ, smul_smul,
      ← mul_assoc]; norm_num
private lemma xx_perp_facts :
    idxXI ∈ localPauliFinset ∧ idxYY ∈ nonLocalPauliFinset ∧ idxYZ ∈ nonLocalPauliFinset ∧
    symplecticOmega idxXX idxXI = 0 ∧ symplecticOmega idxXX idxYY = 0 ∧
    symplecticOmega idxXX idxYZ = 0 ∧ pauliBeta idxXX idxYY = 1 ∧ pauliBeta idxXX idxYZ = 0 ∧
    (pauliPerp idxXX = {0, idxXX, idxXI, idxXX + idxXI} ∪ {0, idxXX, idxYZ, idxXX + idxYZ} ∪
      {0, idxXX, idxYY, idxXX + idxYY}) ∧ (pauliPerp idxXX = {0, idxXX, idxXI, idxXX + idxXI} ∪
      {0, idxXX, idxYY, idxXX + idxYY} ∪ {0, idxXX, idxYZ, idxXX + idxYZ}) := by decide
private lemma xx_sand_of_bit_zero {i : Fin 4} {k : Fin (table5ColCount i)}
    (hk : table5LiftBitAssign i k idxXX = 0) :
    pauliMeasProj idxXX 0 * detOp (table5LiftBitAssign i k) * pauliMeasProj idxXX 0 =
      (1 / 2 : ℂ) • (pauliSubsetOp (pauliPerp idxXX) (nonLocalUpdateGamma idxXX (xxUpdateC2 i k)
        (table5LiftBitAssign i k) 0) + pauliSubsetOp (pauliPerp idxXX)
        (nonLocalUpdateGamma idxXX (xxUpdateC2 i k) (table5LiftBitAssign i k) 1)) := by
  obtain ⟨hXI, hYY, hYZ, hωXI, hωYY, hωYZ, hβYY, hβYZ, hp0, hp1⟩ := xx_perp_facts
  rcases zmod2_cases (table5LiftParity i k) with hp | hp
  · simpa [hk, xxUpdateC2_def, hp] using pauliMeasProj_mul_detOp_of_isNonLocalPauli (a := idxXX)
      pXX.2 0 (isDetAssignment_table5LiftBitAssign i k)
      (hp ▸ isNonLocalParity_table5LiftBitAssign i k) hXI hYZ hYY hωXI hωYZ hωYY hβYZ hp0
  · simpa [hk, xxUpdateC2_def, hp] using pauliMeasProj_mul_detOp_of_isNonLocalPauli (a := idxXX)
      pXX.2 0 (isDetAssignment_table5LiftBitAssign i k)
      (hp ▸ isNonLocalParity_table5LiftBitAssign i k) hXI hYY hYZ hωXI hωYY hωYZ hβYY hp1
private lemma xx_bit_eq (i : Fin 4) (k : Fin (table5ColCount i)) :
    table5LiftBitAssign i k idxXX = if (i = 2 ∨ i = 3) ∧ k.1 = 0 then 1 else 0 := by
  fin_cases i <;> fin_cases k <;>
    simp [table5LiftBitAssign_eval, show idxXX = ((0, 1), (0, 1)) from rfl]

/-- Explicit $X \otimes X$ updates $\Pi_{X\otimes X}^0 A_i \Pi_{X\otimes X}^0$ ($i = 0..3$,
with $1/6, 1/12$ coefficients) and $T_2$ cnc certificates for combined vertices ($i = 2, 3$). -/
theorem AOp_nonLocalUpdate_XX :
    (pauliMeasProj idxXX 0 * AOp 0 * pauliMeasProj idxXX 0 = (1 / 8 : ℂ) • ∑ k : Fin 4,
      (pauliSubsetOp (pauliPerp idxXX) (nonLocalUpdateGamma idxXX (xxUpdateC2 0 k)
        (table5LiftBitAssign 0 k) 0) + pauliSubsetOp (pauliPerp idxXX) (nonLocalUpdateGamma idxXX
        (xxUpdateC2 0 k) (table5LiftBitAssign 0 k) 1))) ∧
    (pauliMeasProj idxXX 0 * AOp 1 * pauliMeasProj idxXX 0 = (1 / 8 : ℂ) • ∑ k : Fin 4,
      (pauliSubsetOp (pauliPerp idxXX) (nonLocalUpdateGamma idxXX (xxUpdateC2 1 k)
        (table5LiftBitAssign 1 k) 0) + pauliSubsetOp (pauliPerp idxXX) (nonLocalUpdateGamma idxXX
        (xxUpdateC2 1 k) (table5LiftBitAssign 1 k) 1))) ∧
    (pauliMeasProj idxXX 0 * AOp 2 * pauliMeasProj idxXX 0 = (1 / 4 : ℂ) • pauliSubsetOp
      (pauliPerp idxXX) (nonLocalUpdateGamma idxXX idxYZ (table5LiftBitAssign 2 1) 1) +
      (1 / 8 : ℂ) • (pauliSubsetOp (pauliPerp idxXX) (nonLocalUpdateGamma idxXX idxYZ
        (table5LiftBitAssign 2 2) 0) + pauliSubsetOp (pauliPerp idxXX) (nonLocalUpdateGamma
        idxXX idxYZ (table5LiftBitAssign 2 2) 1)) + (1 / 8 : ℂ) • (pauliSubsetOp (pauliPerp idxXX)
        (nonLocalUpdateGamma idxXX idxYZ (table5LiftBitAssign 2 3) 0) + pauliSubsetOp
        (pauliPerp idxXX) (nonLocalUpdateGamma idxXX idxYZ (table5LiftBitAssign 2 3) 1))) ∧
    (pauliMeasProj idxXX 0 * AOp 3 * pauliMeasProj idxXX 0 = (1 / 6 : ℂ) • pauliSubsetOp
      (pauliPerp idxXX) (nonLocalUpdateGamma idxXX idxYY (table5LiftBitAssign 3 1) 1) +
      (1 / 12 : ℂ) • ∑ k ∈ ({2, 3, 4, 5} : Finset (Fin 6)), (pauliSubsetOp (pauliPerp idxXX)
        (nonLocalUpdateGamma idxXX idxYZ (table5LiftBitAssign 3 k) 0) + pauliSubsetOp
        (pauliPerp idxXX) (nonLocalUpdateGamma idxXX idxYZ (table5LiftBitAssign 3 k) 1))) ∧
    IsOutcomeAssignment (pauliPerp idxXX : Set PauliIdx)
      (nonLocalUpdateGamma idxXX idxYZ (table5LiftBitAssign 2 1) 1) ∧
    IsOutcomeAssignment (pauliPerp idxXX : Set PauliIdx)
      (nonLocalUpdateGamma idxXX idxYY (table5LiftBitAssign 3 1) 1) := by
  obtain ⟨hXI, hYY, hYZ, hωXI, hωYY, hωYZ, hβYY, hβYZ, hp0, hp1⟩ := xx_perp_facts
  have hxx : idxXX = ((0, 1), (0, 1)) := rfl
  have hs (i) (k : Fin (table5ColCount i)) (hk : k.1 ≠ 0) :=
    xx_sand_of_bit_zero (i := i) (k := k) (by simp [xx_bit_eq, hk])
  refine ⟨?_, ?_, ?_, ?_,
    isOutcomeAssignment_nonLocalUpdateGamma (a := idxXX) pXX.2
      (isDetAssignment_table5LiftBitAssign 2 1) (isNonLocalParity_table5LiftBitAssign 2 1)
      hXI hYY hYZ hωXI hωYY hωYZ hβYY hp1 1,
    isOutcomeAssignment_nonLocalUpdateGamma (a := idxXX) pXX.2
      (isDetAssignment_table5LiftBitAssign 3 1) (isNonLocalParity_table5LiftBitAssign 3 1)
      hXI hYZ hYY hωXI hωYZ hωYY hβYZ hp0 1⟩
  · rw [measProj_AOp_mul]; simp_rw [fun k : Fin 4 => xx_sand_of_bit_zero (i := 0) (k := k)
      (by simp [xx_bit_eq]), ← Finset.smul_sum, smul_smul]; norm_num
  · rw [measProj_AOp_mul]; simp_rw [fun k : Fin 4 => xx_sand_of_bit_zero (i := 1) (k := k)
      (by simp [xx_bit_eq]), ← Finset.smul_sum, smul_smul]; norm_num
  · have h20 := pauliMeasProj_mul_detOp_of_isNonLocalPauli (a := idxXX) pXX.2 0
      (isDetAssignment_table5LiftBitAssign 2 0) (isNonLocalParity_table5LiftBitAssign 2 0)
      hXI hYY hYZ hωXI hωYY hωYZ hβYY hp1
    have hb20 : table5LiftBitAssign 2 0 idxXX = 1 ∧ table5LiftBitAssign 2 0 idxYZ = 1 ∧
        table5LiftBitAssign 2 0 (idxXX + idxYZ) = 1 := by
      simp [table5LiftBitAssign_eval, hxx, show idxYZ = ((1, 1), (1, 0)) from rfl]
    simp only [hb20, one_ne_zero, ↓reduceIte, zmod2_val_one, pow_one] at h20
    have hcomb2 := combine_nonLocalUpdate_pair (a := idxXX) pXX.2.ne_zero
      ((mem_pauliPerp_iff idxXX idxYZ).mpr (symplecticOmega_symm _ _ ▸ hωYZ))
      (ξ := table5LiftBitAssign 2 1) (by simp [xx_bit_eq]) (s := -1) (by simp [hβYZ])
    rw [measProj_AOp_mul, Fin.sum_univ_four, h20, hs 2 1 (by decide), hs 2 2 (by decide),
      hs 2 3 (by decide), add_comm ((1 / 4 : ℂ) • _)]
    simp only [xxUpdateC2_def, table5LiftParity, Matrix.cons_val, one_ne_zero, ↓reduceIte]
    rw [hcomb2]; simp only [smul_add, smul_smul]; norm_num
  · have h30 := pauliMeasProj_mul_detOp_of_isNonLocalPauli (a := idxXX) pXX.2 0
      (isDetAssignment_table5LiftBitAssign 3 0) (isNonLocalParity_table5LiftBitAssign 3 0)
      hXI hYZ hYY hωXI hωYZ hωYY hβYZ hp0
    have hb30 : table5LiftBitAssign 3 0 idxXX = 1 ∧ table5LiftBitAssign 3 0 idxYY = 1 ∧
        table5LiftBitAssign 3 0 (idxXX + idxYY) = 0 := by
      simp [table5LiftBitAssign_eval, hxx, show idxYY = ((1, 1), (1, 1)) from rfl]
    simp only [hb30, one_ne_zero, ↓reduceIte, zmod2_val_zero, pow_zero, zmod2_val_one,
      pow_one] at h30
    have hcomb3 := combine_nonLocalUpdate_pair (a := idxXX) pXX.2.ne_zero
      ((mem_pauliPerp_iff idxXX idxYY).mpr (symplecticOmega_symm _ _ ▸ hωYY))
      (ξ := table5LiftBitAssign 3 1) (by simp [xx_bit_eq]) (s := 1) (by simp [hβYY])
    rw [measProj_AOp_mul, Fin.sum_univ_six, h30, hs 3 1 (by decide), hs 3 2 (by decide),
      hs 3 3 (by decide), hs 3 4 (by decide), hs 3 5 (by decide), add_comm ((1 / 4 : ℂ) • _)]
    simp only [xxUpdateC2_def, table5LiftParity, Matrix.cons_val, ↓reduceIte, one_ne_zero]
    rw [hcomb3]; simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      Finset.sum_singleton, Fin.reduceEq, or_self, not_false_eq_true, smul_add, smul_smul,
      add_assoc]; norm_num

/-- Erratum witness for the printed $i = 2$ $X \otimes X$ update: repeating $\gamma_0^{(3)}$ and
$\gamma_0^{(4)}$ gives $Y \otimes Z$ coordinate $1/4 \ne -1/4$. -/
theorem AOp_nonLocalUpdate_XX_erratum_two :
    pauliMeasProj idxXX 0 * AOp 2 * pauliMeasProj idxXX 0 ≠ (1 / 4 : ℂ) • pauliSubsetOp
      (pauliPerp idxXX) (nonLocalUpdateGamma idxXX idxYZ (table5LiftBitAssign 2 1) 1) +
      (1 / 8 : ℂ) • (pauliSubsetOp (pauliPerp idxXX) (nonLocalUpdateGamma idxXX idxYZ
        (table5LiftBitAssign 2 2) 0) + pauliSubsetOp (pauliPerp idxXX)
        (nonLocalUpdateGamma idxXX idxYZ (table5LiftBitAssign 2 2) 0)) +
      (1 / 8 : ℂ) • (pauliSubsetOp (pauliPerp idxXX) (nonLocalUpdateGamma idxXX idxYZ
        (table5LiftBitAssign 2 3) 0) + pauliSubsetOp (pauliPerp idxXX)
        (nonLocalUpdateGamma idxXX idxYZ (table5LiftBitAssign 2 3) 0)) := by
  intro heq; rw [AOp_nonLocalUpdate_XX.2.2.1] at heq
  have hexp := congrArg (fun M => expectationVecOfOp M nzYZ) heq
  have hadd (A B : Qubit2Op) : expectationVecOfOp (A + B) = expectationVecOfOp A +
      expectationVecOfOp B := by ext a; simp [expectationVecOfOp_apply, add_mul]
  simp only [hadd, ← Complex.ofReal_div, ← Complex.ofReal_one, ← Complex.ofReal_ofNat,
    expectationVecOfOp_smul_real, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    expectationVecOfOp_pauliSubsetOp_apply, show nzYZ.1 = idxYZ from rfl, mem_pauliPerp_iff,
    (by decide : symplecticOmega idxYZ idxXX = 0), ↓reduceIte, nonLocalUpdateGamma_apply,
    zmod2_val_zero, pow_zero, zmod2_val_one, pow_one] at hexp; norm_num at hexp

/-- Erratum witness for the printed $i = 3$ $X \otimes X$ update: $\frac{1}{4}, \frac{1}{8}$
with repeated $\gamma_0^{(j)}$ yield trace $5/4 \ne 5/6$. -/
theorem AOp_nonLocalUpdate_XX_erratum_three :
    pauliMeasProj idxXX 0 * AOp 3 * pauliMeasProj idxXX 0 ≠ (1 / 4 : ℂ) • pauliSubsetOp
      (pauliPerp idxXX) (nonLocalUpdateGamma idxXX idxYY (table5LiftBitAssign 3 1) 1) +
      (1 / 8 : ℂ) • ∑ k ∈ ({2, 3, 4, 5} : Finset (Fin 6)), (pauliSubsetOp (pauliPerp idxXX)
        (nonLocalUpdateGamma idxXX idxYZ (table5LiftBitAssign 3 k) 0) + pauliSubsetOp
        (pauliPerp idxXX) (nonLocalUpdateGamma idxXX idxYZ (table5LiftBitAssign 3 k) 0)) := by
  intro heq; rw [AOp_nonLocalUpdate_XX.2.2.2.1] at heq; have htr := congrArg Matrix.trace heq
  have hne : (0 : PauliIdx) ∈ pauliPerp idxXX ∧ (0 : PauliIdx) ≠ idxYY ∧ (0 : PauliIdx) ≠
      idxXX + idxYY ∧ (0 : PauliIdx) ≠ idxYZ ∧ (0 : PauliIdx) ≠ idxXX + idxYZ := by decide
  have h0m (k) := ((isDetAssignment_iff _).mp (isDetAssignment_table5LiftBitAssign 3 k)).1
  simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Matrix.trace_sum,
    trace_pauliSubsetOp, hne.1, ↓reduceIte, nonLocalUpdateGamma_apply, hne.2.1, hne.2.2.1,
    hne.2.2.2.1, hne.2.2.2.2, h0m, zmod2_val_zero, pow_zero, Finset.sum_const, nsmul_eq_mul,
    show ({2, 3, 4, 5} : Finset (Fin 6)).card = 4 by decide] at htr; norm_num at htr

/-! ### 4. General Post-Measurement Convex Hull Theorem -/

/-- Post-measurement operator $\Pi_a^r A \Pi_a^r / \mathrm{Re}\,\mathrm{Tr}(\Pi_a^r A)$. -/
noncomputable def postMeasOp (a : PauliIdx) (r : ZMod 2) (A : Qubit2Op) : Qubit2Op :=
  ((Matrix.trace (pauliMeasProj a r * A)).re⁻¹ : ℂ) • (pauliMeasProj a r * A * pauliMeasProj a r)
/-- Definitional expansion of `postMeasOp`. -/
lemma postMeasOp_def (a : PauliIdx) (r : ZMod 2) (A : Qubit2Op) : postMeasOp a r A =
    ((Matrix.trace (pauliMeasProj a r * A)).re⁻¹ : ℂ) •
      (pauliMeasProj a r * A * pauliMeasProj a r) := by rfl
/-- Normalized post-measurement expectation vector. -/
noncomputable def postMeasExpectation (a : PauliIdx) (r : ZMod 2) (x : ExpectationVec) :
    ExpectationVec := expectationVecOfOp (postMeasOp a r (opOfExpectationVec x))
/-- Definitional expansion of `postMeasExpectation`. -/
lemma postMeasExpectation_def (a : PauliIdx) (r : ZMod 2) (x : ExpectationVec) :
    postMeasExpectation a r x = expectationVecOfOp (postMeasOp a r (opOfExpectationVec x)) := by
  rfl
/-- Scalar-factored form of `postMeasExpectation`. -/
lemma postMeasExpectation_eq_smul (a : PauliIdx) (r : ZMod 2) (x : ExpectationVec) :
    postMeasExpectation a r x = (Matrix.trace (pauliMeasProj a r * opOfExpectationVec x)).re⁻¹ •
      expectationVecOfOp (pauliMeasProj a r * opOfExpectationVec x * pauliMeasProj a r) := by
  rw [postMeasExpectation_def, postMeasOp_def, ← Complex.ofReal_inv, expectationVecOfOp_smul_real]
/-- Set of all $T_2$ cnc expectation vectors supported on $\langle a \rangle^\perp$. -/
def t2CncVerticesOnPerp (a : PauliIdx) : Set ExpectationVec := {v | ∃ γ : PauliIdx → ZMod 2,
  IsOutcomeAssignment (pauliPerp a : Set PauliIdx) γ ∧
    expectationVecOfOp (pauliSubsetOp (pauliPerp a) γ) = v}
/-- Definitional expansion of `t2CncVerticesOnPerp`. -/
lemma t2CncVerticesOnPerp_def (a : PauliIdx) : t2CncVerticesOnPerp a =
    {v | ∃ γ : PauliIdx → ZMod 2, IsOutcomeAssignment (pauliPerp a : Set PauliIdx) γ ∧
      expectationVecOfOp (pauliSubsetOp (pauliPerp a) γ) = v} := by rfl
/-- Membership characterization of `t2CncVerticesOnPerp`. -/
@[simp] lemma mem_t2CncVerticesOnPerp_iff (a : PauliIdx) (v : ExpectationVec) :
    v ∈ t2CncVerticesOnPerp a ↔ ∃ γ : PauliIdx → ZMod 2, IsOutcomeAssignment
      (pauliPerp a : Set PauliIdx) γ ∧ expectationVecOfOp (pauliSubsetOp (pauliPerp a) γ) = v :=
  by exact Iff.rfl
/-- Every element of `t2CncVerticesOnPerp a` ($a \ne 0$) is an extreme point of $\Lambda_2$. -/
lemma t2CncVerticesOnPerp_subset_extremePoints {a : PauliIdx} (ha : a ≠ 0) :
    t2CncVerticesOnPerp a ⊆ lambda2Set.extremePoints ℝ := fun _ ⟨_, hγ, h⟩ =>
  h ▸ expectationVecOfOp_pauliSubsetOp_pauliPerp_mem_extremePoints ha hγ

private lemma pauliMeasProj_mul_pauliMeasProj_comm {a b : PauliIdx}
    (hω : symplecticOmega a b = 0) (r z : ZMod 2) :
    pauliMeasProj a r * pauliMeasProj b z = pauliMeasProj b z * pauliMeasProj a r := by
  have hc := pauli2Op_commutation a b; rw [hω, zmod2_val_zero, pow_zero, one_smul] at hc
  simp only [pauliMeasProj_def, smul_mul_assoc, mul_smul_comm, smul_smul]; congr 1
  simp only [add_mul, mul_add, one_mul, mul_one, mul_smul_comm, smul_mul_assoc, hc, smul_add,
    smul_smul]; rw [mul_comm ((-1 : ℂ) ^ z.val)]; abel
private lemma pauliMeasProj_mul_eq_stabilizerProjector {a b : PauliIdx} (ha : a ≠ 0) (hb : b ≠ 0)
    (hba : b ≠ a) (hω : symplecticOmega a b = 0) (r z : ZMod 2) :
    ∃ s : StabilizerParam, stabilizerProjector s = pauliMeasProj a r * pauliMeasProj b z := by
  have hab0 : a + b ≠ 0 := fun h => hba (CharTwo.add_eq_zero.mp h).symm
  have ⟨haba, habb⟩ : a + b ≠ a ∧ a + b ≠ b := ⟨by simp [hb], by simp [ha]⟩
  let γ : PauliIdx → ZMod 2 := fun x =>
    if x = a then r else if x = b then z else if x = a + b then r + z + pauliBeta a b else 0
  refine ⟨⟨{0, a, b, a + b}, γ, (isMaxIsotropic_iff_mem_maxIsotropicFinset _).mpr ((by decide :
      ∀ u ∈ nonZeroPauliFinset, ∀ v ∈ nonZeroPauliFinset, v ≠ u → symplecticOmega u v = 0 →
      ({0, u, v, u + v} : Finset PauliIdx) ∈ maxIsotropicFinset) a (mem_nonZeroPauliFinset_iff.mpr
      ha) b (mem_nonZeroPauliFinset_iff.mpr hb) hba hω), by
    rw [Finset.coe_insert, Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton]
    exact outcomeAssignment_of_four_elements hω (by simp [γ, ha.symm, hb.symm, hab0.symm])
      (by simp [γ, hba, haba, habb]), fun x hx => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    simp [γ, hx.2.1, hx.2.2.1, hx.2.2.2]⟩, ?_⟩
  rw [stabilizerProjector_def, Finset.sum_insert (by simp [ha.symm, hb.symm, hab0.symm]),
    Finset.sum_insert (by simp [hba.symm, haba.symm]), Finset.sum_insert (by simp [habb.symm]),
    Finset.sum_singleton]; simp only [γ, ha.symm, hb.symm, hab0.symm, hba, haba, habb,
    ↓reduceIte, zmod2_val_zero, pow_zero, one_smul, pauli2Op_zero, pauliMeasProj_def,
    smul_mul_assoc, mul_smul_comm, smul_smul, show (1 / 2 : ℂ) * (1 / 2 : ℂ) = 1 / 4 by norm_num]
  congr 1; simp only [add_mul, mul_add, one_mul, mul_one, mul_smul_comm, smul_mul_assoc, smul_add,
    pauli2Op_mul_of_commutes hω, smul_smul, ← neg_one_pow_zmod2_add, ← add_assoc]; abel_nf
private lemma prod3_slots (p0 p1 p2 : ZMod 2 → ℝ) (h0 : ∑ u, p0 u = 1) (h1 : ∑ u, p1 u = 1)
    (h2 : ∑ u, p2 u = 1) (α : ZMod 2) :
    (∑ z : ZMod 2 × ZMod 2 × ZMod 2, p0 z.1 * p1 z.2.1 * p2 z.2.2 * (-1 : ℝ) ^ (z.1 + α).val) =
      (-1 : ℝ) ^ α.val * ∑ u, p0 u * (-1 : ℝ) ^ u.val ∧
    (∑ z : ZMod 2 × ZMod 2 × ZMod 2, p0 z.1 * p1 z.2.1 * p2 z.2.2 *
      (-1 : ℝ) ^ (z.2.1 + α).val) = (-1 : ℝ) ^ α.val * ∑ u, p1 u * (-1 : ℝ) ^ u.val ∧
    (∑ z : ZMod 2 × ZMod 2 × ZMod 2, p0 z.1 * p1 z.2.1 * p2 z.2.2 *
      (-1 : ℝ) ^ (z.2.2 + α).val) = (-1 : ℝ) ^ α.val * ∑ u, p2 u * (-1 : ℝ) ^ u.val := by
  simp only [Fintype.sum_prod_type, (by decide : (Finset.univ : Finset (ZMod 2)) = {0, 1}),
    Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)] at *
  rcases zmod2_cases α with rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;>
    simp [eq_sub_of_add_eq' h0, eq_sub_of_add_eq' h1, eq_sub_of_add_eq' h2] <;> ring
private lemma zmod2_half_weight (s : ℝ) :
    (|s| ≤ 1 → ∀ u : ZMod 2, 0 ≤ (1 + (-1 : ℝ) ^ u.val * s) / 2) ∧
    (∑ u : ZMod 2, (1 + (-1 : ℝ) ^ u.val * s) / 2) = 1 ∧
    (∑ u : ZMod 2, (1 + (-1 : ℝ) ^ u.val * s) / 2 * (-1 : ℝ) ^ u.val) = s := by
  have h : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  refine ⟨fun hs u => ?_, by simp [h]; ring, by simp [h]; ring⟩
  rcases abs_le.mp hs with ⟨hl, hr⟩; rcases zmod2_cases u with rfl | rfl <;> simp <;> linarith

private lemma convexHull_t2Cnc_of_perp_coords {a : PauliIdx} (ha : a ≠ 0) (r : ZMod 2)
    (x' : ExpectationVec) (hnot : ∀ b : NonZeroPauli, b.1 ∉ pauliPerp a → x' b = 0)
    (ha_val : x' ⟨a, ha⟩ = (-1 : ℝ) ^ r.val)
    (hxa : ∀ {b : PauliIdx}, b ∈ pauliPerp a → (hb0 : b ≠ 0) → b ≠ a →
      (hab0 : a + b ≠ 0) → x' ⟨a + b, hab0⟩ = (-1 : ℝ) ^ (r + pauliBeta a b).val * x' ⟨b, hb0⟩)
    (habs : ∀ {b : PauliIdx}, b ∈ pauliPerp a → (hb0 : b ≠ 0) → b ≠ a → |x' ⟨b, hb0⟩| ≤ 1) :
    x' ∈ convexHull ℝ (t2CncVerticesOnPerp a) := by
  obtain ⟨c, c₁, c₂, hperp⟩ : ∃ c c₁ c₂, pauliPerp a =
      {0, a, c, a + c} ∪ {0, a, c₁, a + c₁} ∪ {0, a, c₂, a + c₂} := by
    rcases pauliIdx_trichotomy a with rfl | h | h
    · exact absurd rfl ha
    · obtain ⟨c, c₁, c₂, _, _, _, hp, _⟩ := pauliPerp_local_decomp h; exact ⟨c, c₁, c₂, hp⟩
    · obtain ⟨c, c₁, c₂, _, _, _, _, _, _, _, _, hp, _⟩ := pauliPerp_nonLocal_decomp h
      exact ⟨c, c₁, c₂, hp⟩
  have hnodup := perp_eight_nodup ha hperp
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    not_false_eq_true, and_true, ← ne_eq] at hnodup
  have ⟨⟨h0a, h0c, h0ac, h0c₁, h0ac₁, h0c₂, h0ac₂⟩, ⟨hac, _, hac₁, _, hac₂, _⟩, _⟩ := hnodup
  have hpm : c ∈ pauliPerp a ∧ c₁ ∈ pauliPerp a ∧ c₂ ∈ pauliPerp a := by rw [hperp]; simp
  let γ : ZMod 2 × ZMod 2 × ZMod 2 → PauliIdx → ZMod 2 := fun z y =>
    if a = y then r else if c = y then z.1 else if a + c = y then z.1 + (r + pauliBeta a c)
    else if c₁ = y then z.2.1 else if a + c₁ = y then z.2.1 + (r + pauliBeta a c₁)
    else if c₂ = y then z.2.2 else if a + c₂ = y then z.2.2 + (r + pauliBeta a c₂) else 0
  have hγ (z) : γ z a = r ∧ γ z c = z.1 ∧ γ z (a + c) = z.1 + (r + pauliBeta a c) ∧
      γ z c₁ = z.2.1 ∧ γ z (a + c₁) = z.2.1 + (r + pauliBeta a c₁) ∧ γ z c₂ = z.2.2 ∧
      γ z (a + c₂) = z.2.2 + (r + pauliBeta a c₂) := by simp [γ, hnodup]
  let wt (y : NonZeroPauli) (u : ZMod 2) : ℝ := (1 + (-1 : ℝ) ^ u.val * x' y) / 2
  let w : ZMod 2 × ZMod 2 × ZMod 2 → ℝ := fun z =>
    wt ⟨c, h0c.symm⟩ z.1 * wt ⟨c₁, h0c₁.symm⟩ z.2.1 * wt ⟨c₂, h0c₂.symm⟩ z.2.2
  have hsum (y) : ∑ u, wt y u = 1 := (zmod2_half_weight _).2.1
  have hval (y) : ∑ u, wt y u * (-1 : ℝ) ^ u.val = x' y := (zmod2_half_weight _).2.2
  have hw_sum : ∑ z : ZMod 2 × ZMod 2 × ZMod 2, w z = 1 := by
    simp only [w, Fintype.sum_prod_type, ← Finset.mul_sum, hsum, mul_one]
  have hw_comb : ∑ z : ZMod 2 × ZMod 2 × ZMod 2,
      w z • expectationVecOfOp (pauliSubsetOp (pauliPerp a) (γ z)) = x' := by
    ext ⟨d, hd0⟩; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      expectationVecOfOp_pauliSubsetOp_apply]
    by_cases hd : d ∈ pauliPerp a
    · simp only [hd, ↓reduceIte]
      have hslot := prod3_slots (wt ⟨c, h0c.symm⟩) (wt ⟨c₁, h0c₁.symm⟩) (wt ⟨c₂, h0c₂.symm⟩)
        (hsum _) (hsum _) (hsum _)
      rcases (by rw [hperp] at hd; simp [hd0] at hd; tauto : d = a ∨ d = c ∨ d = a + c ∨
          d = c₁ ∨ d = a + c₁ ∨ d = c₂ ∨ d = a + c₂) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp_rw [(hγ _).1, ← Finset.sum_mul, hw_sum, one_mul]; exact ha_val.symm
      · simpa [(hγ _).2.1] using (hslot 0).1.trans (by simp [hval])
      · simp_rw [(hγ _).2.2.1]; rw [(hslot _).1, hval, hxa hpm.1 h0c.symm hac.symm]
      · simpa [(hγ _).2.2.2.1] using (hslot 0).2.1.trans (by simp [hval])
      · simp_rw [(hγ _).2.2.2.2.1]; rw [(hslot _).2.1, hval, hxa hpm.2.1 h0c₁.symm hac₁.symm]
      · simpa [(hγ _).2.2.2.2.2.1] using (hslot 0).2.2.trans (by simp [hval])
      · simp_rw [(hγ _).2.2.2.2.2.2]; rw [(hslot _).2.2, hval, hxa hpm.2.2 h0c₂.symm hac₂.symm]
    · simp [hd, hnot ⟨d, hd0⟩ hd]
  have hz2 : ∀ x y b : ZMod 2, x + y = b + (y + (x + b)) := by decide
  rw [← hw_comb]; refine (convex_convexHull ℝ (t2CncVerticesOnPerp a)).sum_mem (fun z _ =>
    mul_nonneg (mul_nonneg ((zmod2_half_weight _).1 (habs hpm.1 h0c.symm hac.symm) z.1)
      ((zmod2_half_weight _).1 (habs hpm.2.1 h0c₁.symm hac₁.symm) z.2.1))
      ((zmod2_half_weight _).1 (habs hpm.2.2 h0c₂.symm hac₂.symm) z.2.2)) hw_sum fun z _ =>
    subset_convexHull ℝ _ ⟨γ z, isOutcomeAssignment_pauliPerp_of_cosets ha hperp
      (by simp [γ, h0a.symm, h0c.symm, h0ac.symm, h0c₁.symm, h0ac₁.symm, h0c₂.symm, h0ac₂.symm])
      ?_ ?_ ?_, rfl⟩ <;> (simp only [hγ z]; exact hz2 _ _ _)

/-- General post-measurement convex hull containment: for any $x \in \Lambda_2$, any nonzero
$a \in E \setminus \{0\}$, and any $r \in \mathbb{Z}_2$ with positive Born probability,
`postMeasExpectation a r x` lies in the convex hull of `t2CncVerticesOnPerp a`. -/
theorem postMeasExpectation_mem_convexHull_t2Cnc_of_mem_lambda2Set {x : ExpectationVec}
    (hx : x ∈ lambda2Set) {a : PauliIdx} (ha : a ≠ 0) (r : ZMod 2)
    (hpos : 0 < (Matrix.trace (pauliMeasProj a r * opOfExpectationVec x)).re) :
    postMeasExpectation a r x ∈ convexHull ℝ (t2CncVerticesOnPerp a) := by
  let A := opOfExpectationVec x; let p := (Matrix.trace (pauliMeasProj a r * A)).re
  let A' := postMeasOp a r A; let x' := postMeasExpectation a r x
  have hA_herm := opOfExpectationVec_isHermitian x
  have htr_proj : Matrix.trace (pauliMeasProj a r * A) = (p : ℂ) := Complex.ext rfl
    (Complex.conj_eq_iff_im.mp (show star (Matrix.trace (pauliMeasProj a r * A)) = _ by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
        (pauliMeasProj_isHermitian a r).eq, hA_herm.eq, Matrix.trace_mul_comm]))
  have hA'_tr : Matrix.trace A' = 1 := by
    dsimp only [A', postMeasOp]; rw [Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_cycle,
      pauliMeasProj_mul_self, htr_proj, Complex.ofReal_re, ← Complex.ofReal_inv,
      ← Complex.ofReal_mul, inv_mul_cancel₀ hpos.ne', Complex.ofReal_one]
  refine convexHull_t2Cnc_of_perp_coords ha r x' (fun b hb => ?_) ?_ (fun {b} hb _ _ _ => ?_)
    (fun {b} hb hb0 hba => ?_)
  · simp [x', postMeasExpectation, postMeasOp, expectationVecOfOp_apply, trace_sand_mul,
      pauliMeasProj_sandwich_anti ((by decide : ∀ u : ZMod 2, u ≠ 0 → u = 1) _
        (by simpa [mem_pauliPerp_iff] using hb)) r]
  · dsimp only [x']; rw [postMeasExpectation_eq_smul, Pi.smul_apply, smul_eq_mul,
      expectationVecOfOp_apply, trace_sand_mul, pauliMeasProj_mul_pauli2Op, smul_mul_assoc,
      pauliMeasProj_mul_self, mul_smul_comm, Matrix.trace_smul, smul_eq_mul,
      Matrix.trace_mul_comm A, htr_proj]
    rcases zmod2_cases r with rfl | rfl <;> simp [inv_mul_cancel₀ (show p ≠ 0 from hpos.ne')]
  · have hωba := (mem_pauliPerp_iff a b).mp hb
    have hωab := (mem_pauliPerp_iff a (a + b)).mp (pauliPerp_add_self hb)
    have hsand : pauliMeasProj a r * pauli2Op (a + b) * pauliMeasProj a r =
        (((-1 : ℝ) ^ (r + pauliBeta a b).val : ℝ) : ℂ) •
          (pauliMeasProj a r * pauli2Op b * pauliMeasProj a r) := by
      rw [pauliMeasProj_sandwich_comm hωab r, pauliMeasProj_sandwich_comm hωba r,
        pauliBeta_comm (a + b) a, pauliBeta_add_left hωba, pauliBeta_comm b a,
        pauliIdx_add_cancel_left]
      rcases zmod2_cases (r + pauliBeta a b) with h | h <;> simp [h] <;> module
    simp only [x', postMeasExpectation_eq_smul, Pi.smul_apply, smul_eq_mul,
      expectationVecOfOp_apply, trace_sand_mul, hsand, mul_smul_comm, Matrix.trace_smul,
      Complex.re_ofReal_mul]; ring
  · have hωab := symplecticOmega_symm b a ▸ (mem_pauliPerp_iff a b).mp hb
    have hbound (z : ZMod 2) : 0 ≤ (Matrix.trace (A' * pauliMeasProj b z)).re := by
      obtain ⟨s, hs⟩ := pauliMeasProj_mul_eq_stabilizerProjector ha hb0 hba hωab r z
      dsimp only [A', postMeasOp]; rw [smul_mul_assoc, Matrix.trace_smul, smul_eq_mul,
        trace_sand_mul, pauliMeasProj_mul_pauliMeasProj_comm hωab r z, mul_assoc,
        pauliMeasProj_mul_self, ← pauliMeasProj_mul_pauliMeasProj_comm hωab r z, ← hs,
        ← Complex.ofReal_inv, Complex.re_ofReal_mul]
      exact mul_nonneg (inv_nonneg.mpr hpos.le) ((lambda2Set_iff_op_trace_nonneg hA_herm
        (trace_opOfExpectationVec x)).mp ((expectationVecOfOp_opOfExpectationVec x).symm ▸ hx) s)
    have h0 := hbound 0; have h1 := hbound 1
    simp only [pauliMeasProj_def, mul_smul_comm, Matrix.trace_smul, smul_eq_mul, mul_add, mul_one,
      Matrix.trace_add, zmod2_val_zero, pow_zero, one_smul, zmod2_val_one, pow_one, neg_one_smul,
      mul_neg, Matrix.trace_neg, hA'_tr, show (1 / 2 : ℂ) = ((2⁻¹ : ℝ) : ℂ) by norm_num,
      Complex.re_ofReal_mul, Complex.add_re, Complex.ofReal_re, Complex.neg_re,
      ← show x' ⟨b, hb0⟩ = (Matrix.trace (A' * pauli2Op b)).re from
        expectationVecOfOp_apply A' ⟨b, hb0⟩] at h0 h1
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Specialization of `postMeasExpectation_mem_convexHull_t2Cnc_of_mem_lambda2Set` to the
degenerate classical-lift operators `AOp i` ($A_0, A_1, A_2, A_3$). -/
theorem postMeasExpectation_AOp_mem_convexHull_t2Cnc (i : Fin 4) {a : PauliIdx} (ha : a ≠ 0)
    (r : ZMod 2) (hpos : 0 < (Matrix.trace (pauliMeasProj a r * AOp i)).re) :
    postMeasExpectation a r (lambda2RepT (liftTargetIdx i)) ∈
      convexHull ℝ (t2CncVerticesOnPerp a) :=
  postMeasExpectation_mem_convexHull_t2Cnc_of_mem_lambda2Set
    (lambda2RepT_mem_lambda2Set (liftTargetIdx i)) ha r hpos

end Papers.arxiv_2312_10734
