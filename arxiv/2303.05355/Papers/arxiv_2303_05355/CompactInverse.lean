module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffry L. Hirst, Carl Mummert, "Banach's
   theorem in higher order reverse mathematics", arXiv:2303.05355 (v1),
   https://arxiv.org/abs/2303.05355, DOI: https://doi.org/10.3233/COM-230453. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_05355.CompactRange

import Mathlib.Data.List.TFAE
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Pre-Image Selectors on Compact Complete Separable Metric Spaces

This module formalizes Lemmas 6.4–6.5 of Jeffry L. Hirst and Carl Mummert,
*Banach's theorem in higher order reverse mathematics*
(`main.tex`, `arXiv:2303.05355v1`), over Kohlenbach's base system
$\mathsf{RCA}_0^\omega$:

1. **Pre-image selectors (`IsPreimageSelector`, `IsPreimageSelector.pointEq_of_isInj`)**: total
   functionals $I(f, h) : X \to X$ selecting pre-images $f(I(f, h)(y)) =_X y$ on the range of $f$,
   inverting $f$ on its range when $f$ is injective.
2. **Existence from $(\exists^2)$ (`exists_map_preimageSelector_of_modelsExists2`,
   `exists_preimageSelector_of_modelsExists2`, Lemma 6.4 / `\label{inverse}`)**: over
   $\mathsf{RCA}_0^\omega + (\exists^2)$, every compact coded complete separable metric space $X$
   admits a pre-image selector constructed by primitive-recursively iterating a three-clause
   least-index search validated via Bolzano–Weierstrass.
3. **Reversal via $\mathsf{LLPO}_{\min}$ (`modelsExists2_of_cantor_preimageSelector`,
   `modelsExists2_tfae_preimageSelector`, Lemma 6.5 / `\label{inversereversal}`)**: over
   $\mathsf{RCA}_0^\omega$, Kleene's $(\exists^2)$ is equivalent both to the existence of a
   pre-image selector on every compact coded complete separable metric space and to the special
   case $X = 2^{\mathbb{N}}$.
-/

@[expose] public section

open scoped SimpleType

namespace Papers.arxiv_2303_05355

open TypeStructure
open TypeStructure.CombTerm (lam compile_lam compile_lam2 compile_lam3 eval_lam eval_app eval_val
  eval_here eval_v1 eval_v2 eval_v3 eval_v4 v1 v2 v3 v4)
open ExpArith (exp2 exp2_pos exp2_zero exp2_mono exp2_add exp2_succ_eq_two_mul mPair mUnpair1
  mUnpair2 mUnpair1_mPair mUnpair2_mPair subM subM_self subM_zero add_one_le_iff)

/-! ### 1. Telescoping Cauchy Helpers -/

section Helpers

private theorem compile_lam4 {M : TypeStructure} (hC : M.HasCombinators)
    {σ₀ σ₁ σ₂ σ₃ τ : SimpleType} (t : CombTerm M [σ₃, σ₂, σ₁, σ₀] τ)
    (a : M.carrier σ₀) (b : M.carrier σ₁) (c : M.carrier σ₂) (d : M.carrier σ₃) :
    M.app (M.app (M.app (M.app ((((t.lam hC).lam hC).lam hC).lam hC).compile a) b) c) d =
      t.eval (d, c, b, a, PUnit.unit) := by
  rw [compile_lam3, eval_lam]

private theorem compile_lam5 {M : TypeStructure} (hC : M.HasCombinators)
    {σ₀ σ₁ σ₂ σ₃ σ₄ τ : SimpleType} (t : CombTerm M [σ₄, σ₃, σ₂, σ₁, σ₀] τ)
    (a : M.carrier σ₀) (b : M.carrier σ₁) (c : M.carrier σ₂) (d : M.carrier σ₃)
    (e : M.carrier σ₄) :
    M.app (M.app (M.app (M.app (M.app (((((t.lam hC).lam hC).lam hC).lam hC).lam hC).compile
      a) b) c) d) e = t.eval (e, d, c, b, a, PUnit.unit) := by
  rw [compile_lam4, eval_lam]

private theorem lt_of_mul_lt_pos_right {M₀ : Type*} [ExpArith M₀] {a b c : M₀}
    (h : a * c < b * c) : a < b :=
  not_le.mp fun hge ↦ not_le_of_gt h (mul_le_mul_of_nonneg_right hge zero_le)

private theorem le_of_mul_le_pos_right {M₀ : Type*} [ExpArith M₀] {a b c : M₀}
    (hc : 0 < c) (h : a * c ≤ b * c) : a ≤ b :=
  not_lt.mp fun hlt ↦ not_le_of_gt (mul_lt_mul_of_pos_right hlt hc) h

private theorem pos_of_eq_succ {M₀ : Type*} [ExpArith M₀] {n k : M₀} (h : n = k + 1) : 0 < n :=
  h ▸ lt_of_le_of_lt zero_le (ExpArith.lt_add_one k)

private theorem exp2_add_five {M₀ : Type*} [ExpArith M₀] (k : M₀) :
    exp2 (k + 5) = 32 * exp2 k := by
  rw [show (5 : M₀) = 1 + 1 + 1 + 1 + 1 by ring]
  simp only [← add_assoc, exp2_succ_eq_two_mul]; ring

private theorem eq_zero_of_le_one_of_ne_one {M₀ : Type*} [ExpArith M₀] {a : M₀}
    (ha : a ≤ 1) (hne : a ≠ 1) : a = 0 := by
  rcases eq_or_lt_of_le (zero_le : 0 ≤ a) with h0 | hpos
  · exact h0.symm
  · exact absurd (le_antisymm ha (one_le_of_ne_zero (ne_of_gt hpos))) hne

private theorem eq_one_of_le_one_of_ne_zero {M₀ : Type*} [ExpArith M₀] {a : M₀}
    (ha : a ≤ 1) (hne : a ≠ 0) : a = 1 :=
  le_antisymm ha (one_le_of_ne_zero hne)

private theorem ite_one_zero_eq_zero_iff {M₀ : Type*} [ExpArith M₀] (P : Prop) [Decidable P] :
    (if P then (1 : M₀) else 0) = 0 ↔ ¬ P := by
  by_cases h : P <;> simp [h]

private theorem app_base_b {M : TypeStructure} (f : M.carrier (.base ⇒ .base))
    (x : M.carrier .base) : M.app f x = M.ofNat (M.evalNat1 f (M.toNat x)) := by
  rw [M.evalNat1_def, M.ofNat_toNat, M.ofNat_toNat]

private theorem app_nat1 {M : TypeStructure} {op : M.carrier (.base ⇒ .base)}
    {f : M.natCarrier → M.natCarrier} (h : ∀ a, M.app op (M.ofNat a) = M.ofNat (f a))
    (x : M.carrier .base) : M.app op x = M.ofNat (f (M.toNat x)) := by
  conv_lhs => rw [← M.ofNat_toNat x, h]

private theorem app_nat2 {M : TypeStructure} {op : M.carrier (.base ⇒ .base ⇒ .base)}
    {f : M.natCarrier → M.natCarrier → M.natCarrier}
    (h : ∀ a b, M.app (M.app op (M.ofNat a)) (M.ofNat b) = M.ofNat (f a b))
    (x y : M.carrier .base) : M.app (M.app op x) y = M.ofNat (f (M.toNat x) (M.toNat y)) := by
  conv_lhs => rw [← M.ofNat_toNat x, ← M.ofNat_toNat y, h]

private theorem bool_app_eq_ite {M : TypeStructure} (x : M.carrier .base) (P : Prop) [Decidable P]
    (hle : M.toNat x ≤ 1) (h1 : M.toNat x = 1 ↔ P) : x = M.ofNat (if P then 1 else 0) :=
  ofNat_toNat_eq _ _ <| by
    split_ifs with h <;> [exact h1.mpr h; exact eq_zero_of_le_one_of_ne_one hle (mt h1.mp h)]

private theorem app_opLeInd_b {M : TypeStructure} (hA : M.HasArithOps) (x y : M.carrier .base)
    [Decidable (M.toNat x ≤ M.toNat y)] :
    M.app (M.app (opLeInd hA) x) y = M.ofNat (if M.toNat x ≤ M.toNat y then 1 else 0) := by
  conv_lhs => rw [← M.ofNat_toNat x, ← M.ofNat_toNat y]
  exact bool_app_eq_ite _ _ (eval_opLeInd_le hA _ _) (eval_opLeInd_eq_one_iff hA _ _)

private theorem app_opNot01_b {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps)
    (x : M.carrier .base) [Decidable (M.toNat x = 0)] :
    M.app (opNot01 hC hA) x = M.ofNat (if M.toNat x = 0 then 1 else 0) := by
  conv_lhs => rw [← M.ofNat_toNat x]
  exact bool_app_eq_ite _ _ (evalNat1_opNot01_le hC hA _) (evalNat1_opNot01_eq_one_iff hC hA _)

private theorem app_opIte01_b {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps)
    (c a b : M.carrier .base) [Decidable (M.toNat c = 0)] :
    M.app (M.app (M.app (opIte01 hC hA) c) a) b =
      M.ofNat (if M.toNat c = 0 then M.toNat b else M.toNat a) := by
  conv_lhs => rw [← M.ofNat_toNat c, ← M.ofNat_toNat a, ← M.ofNat_toNat b]
  split_ifs with hc <;> [rw [hc, app_opIte01_zero]; exact app_opIte01_of_ne_zero hC hA hc _ _]

private theorem dNum_add_two_lt_40_of_distLtPow2 {M : TypeStructure} (X : CodedCSMS M)
    {p q : M.carrier (.base ⇒ .base)} (hp : X.IsPoint p) (hq : X.IsPoint q)
    {m : M.natCarrier} (h : X.DistLtPow2 p q m) : X.dNum p q (m + 2) < 40 := by
  obtain ⟨k, hk⟩ := (X.distLtPow2_iff).mp h
  have hm5 : exp2 ((m + 2) + 3) = 32 * exp2 m :=
    (show (m + 2) + 3 = m + 5 by ring) ▸ exp2_add_five m
  have h32 : (0 : M.natCarrier) < 32 := pos_of_eq_succ (show (32 : M.natCarrier) = 31 + 1 by ring)
  refine lt_of_mul_lt_pos_right (c := exp2 (k + 3)) ?_
  rcases le_total k (m + 2) with hkm | hmk
  · exact ((X.dNum_cauchy hp hq hkm).2.trans_eq (by rw [hm5]; ring)).trans_lt
      ((mul_lt_mul_of_pos_left hk h32).trans_le
        (le_of_le_of_eq (le_self_add : _ ≤ _ + 8 * exp2 (k + 3)) (by ring)))
  · refine (hm5 ▸ (X.dNum_cauchy hp hq hmk).1).trans_lt ?_
    rw [mul_left_comm, show 40 * exp2 (k + 3) = 32 * exp2 (k + 3) + 8 * exp2 (k + 3) by ring]
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right le_self_add zero_le) hk) h32) le_rfl

private theorem dNum_le_telescope {M : TypeStructure} (X : CodedCSMS M) (hC : M.HasCombinators)
    (hA : M.HasArithOps) (hQF : M.ModelsQFIA) {P : M.carrier (.base ⇒ .base ⇒ .base)}
    (hP : ∀ j, X.IsPoint (M.app P (M.ofNat j)))
    (hstep : ∀ j, X.dNum (M.app P (M.ofNat j)) (M.app P (M.ofNat (j + 1))) (j + 8) ≤ 40) :
    ∀ m n : M.natCarrier, m ≤ n →
      X.DistLePow2 (M.app P (M.ofNat m)) (M.app P (M.ofNat n)) (m + 1) := by
  classical
  intro m n hmn; obtain ⟨d, rfl⟩ := exists_add_of_le hmn
  rw [X.distLePow2_iff, X.distGtPow2_iff]; rintro ⟨k, hk⟩
  set L := k + m + d + 8; set EL := exp2 (L + 3); let Q0 := M.app P (M.ofNat m)
  let lhs := (lam hC <| .app (.app (.val (opAdd hA)) (.app (.app (.val (opMul hA))
    (.app (.app (.app (.val (X.opDNum hC hA)) (.val Q0)) (.app (.val P) (.app (.app (.val
    (opAdd hA)) (.val (M.ofNat m))) .here))) (.val (M.ofNat L)))) (.app (.val (opExp2 hA))
    (.app (.app (.val (opAdd hA)) (.val (M.ofNat (m + 3)))) .here)))) (.val (M.ofNat EL))).compile
  have hl (r) : M.evalNat1 lhs r =
      X.dNum Q0 (M.app P (M.ofNat (m + r))) L * exp2 (m + r + 3) + EL := by
    simp only [lhs, M.evalNat1_def, compile_lam, eval_app, eval_val, eval_here, app_nat2
      (app_opAdd hA), app_opExp2, M.toNat_ofNat, ofNat_toNat_eq _ _ (X.toNat_app_opDNum hC hA _ _
      _), app_nat2 (app_opMul hA), show m + 3 + r = m + r + 3 by ring]
  have hbound : X.dNum Q0 (M.app P (M.ofNat (m + d))) L * exp2 (m + d + 3) ≤ EL * exp2 d := by
    refine le_trans (le_self_add : _ ≤ _ + EL) ?_; rw [← hl d]
    let p := (lam hC <| .app (.app (.val (opImp01 hC hA)) (.app (.app (.val (opLeInd hA)) .here)
      (.val (M.ofNat d)))) (.app (.app (.val (opLeInd hA)) (.app (.val lhs) .here)) (.app (.app
      (.val (opMul hA)) (.val (M.ofNat EL))) (.app (.val (opExp2 hA)) .here)))).compile
    have hp (r) : M.evalNat1 p r = M.toNat (M.app (M.app (opImp01 hC hA) (M.ofNat (if r ≤ d
        then 1 else 0))) (M.ofNat (if M.evalNat1 lhs r ≤ EL * exp2 r then 1 else 0))) := by
      conv_lhs => rw [M.evalNat1_def]; simp only [p, compile_lam, eval_app, eval_val, eval_here,
        app_base_b lhs, app_opExp2, app_nat2 (app_opMul hA), app_opLeInd_b, M.toNat_ofNat]
    refine hQF.ind_bool hC hA p (fun r ↦ (hp r).symm ▸ toNat_app_opImp01_le hC hA _ _)
      (fun r ↦ r ≤ d → M.evalNat1 lhs r ≤ EL * exp2 r) (fun r ↦ (hp r).symm ▸
        (toNat_app_opImp01_eq_one_iff hC hA _ _).trans (by simp only [ne_eq,
          ite_one_zero_eq_zero_iff, not_not])) (fun _ ↦ by
        rw [hl, add_zero, X.dNum_self (hP m), zero_mul, zero_add, exp2_zero, mul_one])
      (fun r ih hr1 ↦ ?_) d le_rfl
    rw [hl] at ih ⊢; have ih' := ih (le_trans le_self_add hr1)
    let Q1 := M.app P (M.ofNat (m + r)); let Q2 := M.app P (M.ofNat (m + r + 1))
    have hmL : m + r + 8 ≤ L := le_trans (add_le_add (add_le_add le_rfl (le_trans le_self_add
      hr1)) le_rfl) ((show L = m + d + 8 + k by ring) ▸ le_self_add)
    have hstepL : (X.dNum Q1 Q2 L + 1) * exp2 (m + r + 4) ≤ EL := le_of_mul_le_pos_right
        (pos_of_eq_succ (show (128 : M.natCarrier) = 127 + 1 by ring)) <| by
      have h128 : exp2 ((m + r + 8) + 3) = 128 * exp2 (m + r + 4) := by
        rw [show (m + r + 8) + 3 = ((m + r + 4 + 5) + 1) + 1 by ring, exp2_succ_eq_two_mul,
          exp2_succ_eq_two_mul, exp2_add_five]; ring
      rw [show ((X.dNum Q1 Q2 L + 1) * exp2 (m + r + 4)) * 128 =
        X.dNum Q1 Q2 L * exp2 ((m + r + 8) + 3) + exp2 ((m + r + 8) + 3) by rw [h128]; ring]
      exact (add_le_add ((X.dNum_cauchy (hP _) (hP _) hmL).2.trans (mul_le_mul_of_nonneg_right
        ((add_le_add (hstep _) le_rfl).trans_eq (by ring)) zero_le : _ ≤ 48 * EL))
        (exp2_mono (add_le_add hmL le_rfl))).trans
          ((show EL * (128 : M.natCarrier) = 48 * EL + EL + 79 * EL by ring) ▸ le_self_add)
    rw [show m + (r + 1) + 3 = m + r + 4 by ring, show m + (r + 1) = m + r + 1 by ring]
    calc X.dNum Q0 Q2 L * exp2 (m + r + 4) + EL
        ≤ (X.dNum Q0 Q1 L + X.dNum Q1 Q2 L + 1) * exp2 (m + r + 4) + EL := add_le_add
          (mul_le_mul_of_nonneg_right (X.dNum_triangle (hP m) (hP _) (hP _) L) zero_le) le_rfl
      _ = 2 * (X.dNum Q0 Q1 L * exp2 (m + r + 3)) +
            ((X.dNum Q1 Q2 L + 1) * exp2 (m + r + 4) + EL) := by
          rw [show m + r + 4 = (m + r + 3) + 1 by ring, exp2_succ_eq_two_mul]; ring
      _ ≤ 2 * (X.dNum Q0 Q1 L * exp2 (m + r + 3) + EL) :=
          (add_le_add le_rfl (add_le_add hstepL le_rfl)).trans_eq (by ring)
      _ ≤ EL * exp2 (r + 1) :=
          (mul_le_mul_of_nonneg_left ih' zero_le).trans_eq (by rw [exp2_succ_eq_two_mul]; ring)
  let Qd := M.app P (M.ofNat (m + d))
  have hLm3 : X.dNum Q0 Qd L * exp2 (m + 3) ≤ EL := le_of_mul_le_pos_right (exp2_pos d) <| by
    rw [mul_assoc, ← exp2_add (m + 3) d, show (m + 3) + d = m + d + 3 by ring]; exact hbound
  have hm3 : exp2 (m + 3) = 4 * exp2 (m + 1) := by
    rw [show m + 3 = ((m + 1) + 1) + 1 by ring, exp2_succ_eq_two_mul, exp2_succ_eq_two_mul]; ring
  have h1 := mul_le_mul_of_nonneg_right (X.dNum_cauchy (hP m) (hP (m + d))
    ((show L = k + (m + d + 8) by ring) ▸ le_self_add : k ≤ L)).1
    (zero_le : 0 ≤ 4 * exp2 (m + 1))
  rw [show (X.dNum Q0 Qd k * EL) * (4 * exp2 (m + 1)) = (X.dNum Q0 Qd k * exp2 (m + 1)) * (4 * EL)
    by ring, show (X.dNum Q0 Qd L * exp2 (k + 3) + 8 * EL) * (4 * exp2 (m + 1)) =
      (X.dNum Q0 Qd L * exp2 (m + 3)) * exp2 (k + 3) + 32 * exp2 (m + 1) * EL by
      rw [hm3]; ring] at h1
  exact not_lt_of_ge (le_of_mul_le_pos_right (mul_pos (pos_of_eq_succ
    (show (4 : M.natCarrier) = 3 + 1 by ring)) (exp2_pos (L + 3))) <| h1.trans ((add_le_add
      (mul_le_mul_of_nonneg_right hLm3 zero_le) le_rfl).trans ((show (exp2 (k + 3) + 8 *
        exp2 (m + 1)) * (4 * EL) = (EL * exp2 (k + 3) + 32 * exp2 (m + 1) * EL) +
          3 * EL * exp2 (k + 3) by ring) ▸ le_self_add))) hk

end Helpers

/-! ### 2. Lemmas 6.4 & 6.5: Pre-Image Selectors -/

/-- Specification of a pre-image selector $I$ on a coded metric space $X$: whenever $f : X \to X$
maps points of $X$ into $X$ with modulus of uniform continuity $h$, $I(f, h)$ maps points of $X$
into $X$ and satisfies $f(I(f, h)(y)) =_X y$ for every $y$ in the range of $f$. -/
def IsPreimageSelector {M : TypeStructure} (X : CodedCSMS M)
    (I : M.carrier (((.base ⇒ .base) ⇒ (.base ⇒ .base)) ⇒
      (.base ⇒ .base) ⇒ (.base ⇒ .base) ⇒ (.base ⇒ .base))) : Prop :=
  ∀ (f : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base)))
    (h : M.carrier (.base ⇒ .base)),
    X.MapsPoints X f → X.IsModulusUniformCont X f h →
    X.MapsPoints X (M.app (M.app I f) h) ∧
    ∀ y : M.carrier (.base ⇒ .base), X.IsPoint y →
      (∃ p : M.carrier (.base ⇒ .base), X.IsPoint p ∧ X.PointEq (M.app f p) y) →
      X.PointEq (M.app f (M.app (M.app (M.app I f) h) y)) y

/-- Injective-inverse specialization of `IsPreimageSelector` (`main.tex` Lemma 6.4): when $f$ is
injective with modulus $h$, $I(f, h)(f(x)) =_X x$ for every $x \in X$. -/
theorem IsPreimageSelector.pointEq_of_isInj {M : TypeStructure} {X : CodedCSMS M}
    {I : M.carrier (((.base ⇒ .base) ⇒ (.base ⇒ .base)) ⇒
      (.base ⇒ .base) ⇒ (.base ⇒ .base) ⇒ (.base ⇒ .base))}
    (hI : IsPreimageSelector X I) {f : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base))}
    {h : M.carrier (.base ⇒ .base)} (hInj : X.IsInj X f) (hMod : X.IsModulusUniformCont X f h)
    {x : M.carrier (.base ⇒ .base)} (hx : X.IsPoint x) :
    X.PointEq (M.app (M.app (M.app I f) h) (M.app f x)) x := by
  obtain ⟨hMap0, hInj'⟩ := (X.isInj_iff X).mp hInj
  have hMP := ((X.isMap_iff X).mp hMap0).1
  have hMap := (X.mapsPoints_iff X).mp hMP
  obtain ⟨hIMap0, hISel⟩ := hI f h hMP hMod
  have hIMap := (X.mapsPoints_iff X).mp hIMap0
  have hfx := hMap x hx
  exact hInj' _ x (hIMap _ hfx) hx (hISel _ hfx ⟨x, hx, X.pointEq_refl hfx⟩)

section PreimageConstruction

variable {M : TypeStructure} (X : CodedCSMS M) (hC : M.HasCombinators) (hA : M.HasArithOps)
  (E : M.carrier ((.base ⇒ .base) ⇒ .base))
  (lenSeq : M.carrier (.base ⇒ .base)) (ptNet : M.carrier (.base ⇒ .base ⇒ .base ⇒ .base))

private noncomputable def opBoostMod : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base)) :=
  (lam hC <| lam hC <| .app (.app (.val (opMax hC hA))
    (.app v1 (.app (.app (.val (opAdd hA)) .here) (.val (M.ofNat 1)))))
    (.app (.app (.val (opAdd hA)) .here) (.val (M.ofNat 10)))).compile

private theorem evalNat1_app_opBoostMod (h : M.carrier (.base ⇒ .base)) (k : M.natCarrier) :
    M.evalNat1 (M.app (opBoostMod hC hA) h) k = max (M.evalNat1 h (k + 1)) (k + 10) := by
  conv_lhs => rw [M.evalNat1_def]
  simp only [opBoostMod, compile_lam2, eval_app, eval_val, eval_here, eval_v1,
    app_opAdd, app_base_b h, toNat_app_opMax, M.toNat_ofNat]

private noncomputable def opBoostPt :
    M.carrier ((.base ⇒ .base) ⇒ .base ⇒ .base ⇒ (.base ⇒ .base)) :=
  (lam hC <| lam hC <| lam hC <| .app (.app (.val ptNet) .here)
    (.app (.app (.val (opBoostMod hC hA)) v2) v1)).compile

private theorem app_opBoostPt (h : M.carrier (.base ⇒ .base)) (m i : M.natCarrier) :
    M.app (M.app (M.app (opBoostPt hC hA ptNet) h) (M.ofNat m)) (M.ofNat i) =
      M.app (M.app ptNet (M.ofNat i)) (M.ofNat (M.evalNat1 (M.app (opBoostMod hC hA) h) m)) := by
  simp only [opBoostPt, compile_lam3, eval_app, eval_val, eval_here, eval_v1, eval_v2]
  rw [app_base_b (M.app (opBoostMod hC hA) h), M.toNat_ofNat]

private noncomputable def opValidAt :
    M.carrier (((.base ⇒ .base) ⇒ (.base ⇒ .base)) ⇒ (.base ⇒ .base) ⇒ (.base ⇒ .base) ⇒
      .base ⇒ .base ⇒ .base) :=
  let dBool := opDistLtPow2Bool X hC hA E
  let bPt := opBoostPt hC hA ptNet
  let bMod := opBoostMod hC hA
  let innerMiss : CombTerm M [.base, .base, .base, .base ⇒ .base, .base ⇒ .base,
      (.base ⇒ .base) ⇒ (.base ⇒ .base)] (.base ⇒ .base) :=
    lam hC <|
      let jTerm := .app (.app (.val (opAdd hA))
        (.app (.app (.val (opAdd hA)) v3) (.val (M.ofNat 1)))) v1
      let xkj := .app (.app (.app (.val bPt) (.there v4)) jTerm) .here
      let xim := .app (.app (.app (.val bPt) (.there v4)) v3) v2
      let c1 := .app (.app (.app (.val dBool) (.app (.there (.there v4)) xkj)) v4) jTerm
      let c2 := .app (.app (.app (.val dBool) xkj) xim)
        (.app (.app (.val (opAdd hA)) v3) (.val (M.ofNat 7)))
      .app (.val (opNot01 hC hA)) (.app (.app (.val (opAnd01 hC hA)) c1) c2)
  let clause2 : CombTerm M [.base, .base, .base ⇒ .base, .base ⇒ .base,
      (.base ⇒ .base) ⇒ (.base ⇒ .base)] .base :=
    .app (.val E) (lam hC <|
      let jTerm := .app (.app (.val (opAdd hA))
        (.app (.app (.val (opAdd hA)) v2) (.val (M.ofNat 1)))) .here
      .app (.app (.val (opBddEx hC hA)) innerMiss)
        (.app (.val lenSeq) (.app (.app (.val bMod) v4) jTerm)))
  let clause1 : CombTerm M [.base, .base, .base ⇒ .base, .base ⇒ .base,
      (.base ⇒ .base) ⇒ (.base ⇒ .base)] .base :=
    .app (.app (.app (.val dBool)
      (.app v4 (.app (.app (.app (.val bPt) v3) v1) .here))) v2) v1
  (lam hC <| lam hC <| lam hC <| lam hC <| lam hC <|
    .app (.app (.val (opAnd01 hC hA)) clause1) clause2).compile

private theorem opValidAt_spec (hQF : M.ModelsQFIA) (hE : M.IsKleeneExists2On E)
    (f : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base))) (h y : M.carrier (.base ⇒ .base))
    (m i : M.natCarrier) :
    let hP := M.app (opBoostMod hC hA) h
    let xim := M.app (M.app ptNet (M.ofNat i)) (M.ofNat (M.evalNat1 hP m))
    M.toNat (M.app (M.app (M.app (M.app (M.app (opValidAt X hC hA E lenSeq ptNet) f) h) y)
        (M.ofNat m)) (M.ofNat i)) ≤ 1 ∧
      (M.toNat (M.app (M.app (M.app (M.app (M.app (opValidAt X hC hA E lenSeq ptNet) f) h) y)
          (M.ofNat m)) (M.ofNat i)) = 1 ↔
        X.DistLtPow2 (M.app f xim) y m ∧
        ∀ s : M.natCarrier, ∃ k ≤ M.evalNat1 lenSeq (M.evalNat1 hP (m + 1 + s)),
          let xkj := M.app (M.app ptNet (M.ofNat k)) (M.ofNat (M.evalNat1 hP (m + 1 + s)))
          X.DistLtPow2 (M.app f xkj) y (m + 1 + s) ∧ X.DistLtPow2 xkj xim (m + 7)) := by
  intro hP xim
  let dBool := opDistLtPow2Bool X hC hA E
  let bPt := opBoostPt hC hA ptNet
  let c1Val := M.toNat (M.app (M.app (M.app dBool (M.app f xim)) y) (M.ofNat m))
  let sSeq : M.carrier (.base ⇒ .base) :=
    (lam hC <|
      let jTerm := .app (.app (.val (opAdd hA)) (.val (M.ofNat (m + 1)))) .here
      let missS := lam hC <|
        let jT := .app (.app (.val (opAdd hA)) (.val (M.ofNat (m + 1)))) v1
        let xkj := .app (.app (.app (.val bPt) (.val h)) jT) .here
        .app (.val (opNot01 hC hA)) (.app (.app (.val (opAnd01 hC hA))
          (.app (.app (.app (.val dBool) (.app (.val f) xkj)) (.val y)) jT))
          (.app (.app (.app (.val dBool) xkj) (.val xim)) (.val (M.ofNat (m + 7)))))
      .app (.app (.val (opBddEx hC hA)) missS)
        (.app (.val lenSeq) (.app (.val hP) jTerm))).compile
  have happ : M.app (M.app (M.app (M.app (M.app (opValidAt X hC hA E lenSeq ptNet) f) h) y)
      (M.ofNat m)) (M.ofNat i) =
      M.app (M.app (opAnd01 hC hA) (M.ofNat c1Val)) (M.ofNat (M.evalApp2 E sSeq)) := by
    rw [opValidAt, compile_lam5]
    simp only [eval_app, eval_val, eval_here, eval_v1, eval_v2, eval_v3, eval_v4]
    have hx_eq : M.app (M.app (M.app bPt h) (M.ofNat m)) (M.ofNat i) = xim :=
      app_opBoostPt hC hA ptNet h m i
    rw [hx_eq, show M.app (M.app (M.app dBool (M.app f xim)) y) (M.ofNat m) = M.ofNat c1Val from
      (M.ofNat_toNat _).symm]
    congr 1
    rw [M.evalApp2_def, M.ofNat_toNat]; congr 1
    refine M.ext_app fun s ↦ ?_
    simp only [sSeq, compile_lam, eval_lam, eval_app, eval_val, eval_here, eval_v2, eval_v4,
      app_opAdd]
    congr 2
    refine M.ext_app fun k ↦ ?_
    simp only [eval_lam, eval_app, eval_val, eval_here, eval_v1, eval_v2, eval_v3, eval_v4,
      CombTerm.eval_there, app_opAdd]
    dsimp only [bPt, dBool]; rw [hx_eq]
  rw [happ]
  refine ⟨toNat_app_opAnd01_le hC hA _ _, (toNat_app_opAnd01_eq_one_iff hC hA _ _).trans ?_⟩
  have hc1 := opDistLtPow2Bool_spec X hC hA hE (M.app f xim) y m
  have hc1_ne : c1Val ≠ 0 ↔ c1Val = 1 :=
    ⟨eq_one_of_le_one_of_ne_zero hc1.1, fun h1 ↦ h1 ▸ one_ne_zero⟩
  have hc1_iff : c1Val ≠ 0 ↔ X.DistLtPow2 (M.app f xim) y m := hc1_ne.trans hc1.2
  refine and_congr hc1_iff ?_
  rw [ne_eq, hE.2 sSeq]; push Not
  refine forall_congr' fun s ↦ ?_
  set j := m + 1 + s
  let missS : M.carrier (.base ⇒ .base) :=
    (lam hC <|
      let xkj := .app (.app (.app (.val bPt) (.val h)) (.val (M.ofNat j))) .here
      .app (.val (opNot01 hC hA)) (.app (.app (.val (opAnd01 hC hA))
        (.app (.app (.app (.val dBool) (.app (.val f) xkj)) (.val y)) (.val (M.ofNat j))))
        (.app (.app (.app (.val dBool) xkj) (.val xim)) (.val (M.ofNat (m + 7)))))).compile
  have hs_ev : M.evalNat1 sSeq s =
      M.toNat (M.app (M.app (opBddEx hC hA) missS)
        (M.ofNat (M.evalNat1 lenSeq (M.evalNat1 hP j)))) := by
    conv_lhs => rw [M.evalNat1_def]
    simp only [sSeq, j, compile_lam, eval_app, eval_val, eval_here, app_opAdd, app_base_b hP,
      app_base_b lenSeq, M.toNat_ofNat]
    congr 3; refine M.ext_app fun u ↦ ?_
    simp only [missS, j, compile_lam, eval_lam, eval_app, eval_val, eval_here, eval_v1, app_opAdd]
  have hmiss_iff (k : M.natCarrier) : M.evalNat1 missS k = 0 ↔
      X.DistLtPow2 (M.app f (M.app (M.app ptNet (M.ofNat k)) (M.ofNat (M.evalNat1 hP j)))) y j ∧
        X.DistLtPow2 (M.app (M.app ptNet (M.ofNat k)) (M.ofNat (M.evalNat1 hP j))) xim (m + 7) := by
    set xkj := M.app (M.app ptNet (M.ofNat k)) (M.ofNat (M.evalNat1 hP j))
    conv_lhs => rw [M.evalNat1_def]
    simp only [missS, compile_lam, eval_app, eval_val, eval_here,
      show M.app (M.app (M.app bPt h) (M.ofNat j)) (M.ofNat k) = xkj from
        app_opBoostPt hC hA ptNet h j k]
    set a := M.toNat (M.app (M.app (M.app dBool (M.app f xkj)) y) (M.ofNat j))
    set b := M.toNat (M.app (M.app (M.app dBool xkj) xim) (M.ofNat (m + 7)))
    rw [show M.app (M.app (M.app dBool (M.app f xkj)) y) (M.ofNat j) = M.ofNat a from
        (M.ofNat_toNat _).symm,
      show M.app (M.app (M.app dBool xkj) xim) (M.ofNat (m + 7)) = M.ofNat b from
        (M.ofNat_toNat _).symm,
      ← M.ofNat_toNat (M.app (M.app (opAnd01 hC hA) (M.ofNat a)) (M.ofNat b)),
      ← M.evalNat1_def, evalNat1_opNot01_eq_zero_iff]
    have ha := opDistLtPow2Bool_spec X hC hA hE (M.app f xkj) y j
    have hb := opDistLtPow2Bool_spec X hC hA hE xkj xim (m + 7)
    rw [show (M.toNat (M.app (M.app (opAnd01 hC hA) (M.ofNat a)) (M.ofNat b)) ≠ 0) ↔
        M.toNat (M.app (M.app (opAnd01 hC hA) (M.ofNat a)) (M.ofNat b)) = 1 from
      ⟨eq_one_of_le_one_of_ne_zero (toNat_app_opAnd01_le hC hA a b), fun h1 ↦ h1 ▸ one_ne_zero⟩,
      toNat_app_opAnd01_eq_one_iff]
    have ha_ne : a ≠ 0 ↔ a = 1 :=
      ⟨eq_one_of_le_one_of_ne_zero ha.1, fun h1 ↦ h1 ▸ one_ne_zero⟩
    have hb_ne : b ≠ 0 ↔ b = 1 :=
      ⟨eq_one_of_le_one_of_ne_zero hb.1, fun h1 ↦ h1 ▸ one_ne_zero⟩
    exact and_congr (ha_ne.trans ha.2) (hb_ne.trans hb.2)
  set exVal := M.toNat (M.app (M.app (opBddEx hC hA) missS)
    (M.ofNat (M.evalNat1 lenSeq (M.evalNat1 hP j))))
  have hex_iff : exVal ≠ 0 ↔ exVal = 1 :=
    ⟨eq_one_of_le_one_of_ne_zero (toNat_app_opBddEx_le hC hA _ _), fun h1 ↦ h1 ▸ one_ne_zero⟩
  rw [hs_ev, hex_iff, toNat_app_opBddEx_eq_one_iff hC hA hQF]
  exact exists_congr fun k ↦ and_congr_right fun _ ↦ hmiss_iff k

private noncomputable def opInvState :
    M.carrier (((.base ⇒ .base) ⇒ (.base ⇒ .base)) ⇒ (.base ⇒ .base) ⇒ (.base ⇒ .base) ⇒
      .base ⇒ .base) :=
  let vAt := opValidAt X hC hA E lenSeq ptNet
  let dBool := opDistLtPow2Bool X hC hA E
  let bPt := opBoostPt hC hA ptNet
  let bMod := opBoostMod hC hA
  let initIdx : CombTerm M [.base ⇒ .base, .base ⇒ .base, (.base ⇒ .base) ⇒ (.base ⇒ .base)]
      .base :=
    .app (.app (.val (opBddMin hC hA)) (lam hC <| .app (.val (opNot01 hC hA))
      (.app (.app (.app (.app (.app (.val vAt) v3) v2) v1) (.val (M.ofNat 0))) .here)))
      (.app (.val lenSeq) (.app (.app (.val bMod) v1) (.val (M.ofNat 0))))
  let step : CombTerm M [.base ⇒ .base, .base ⇒ .base, (.base ⇒ .base) ⇒ (.base ⇒ .base)]
      (.base ⇒ .base ⇒ .base) :=
    lam hC <| lam hC <|
      let m1 := .app (.app (.val (opAdd hA)) v1) (.val (M.ofNat 1))
      let prevPt := .app (.app (.app (.val bPt) v3) (.app (.val (opMUnpair1 hC hA)) .here))
        (.app (.val (opMUnpair2 hC hA)) .here)
      let candPred := lam hC <|
        let xCand := .app (.app (.app (.val bPt) v4) (.app (.app (.val (opAdd hA)) v2)
          (.val (M.ofNat 1)))) .here
        let prevP := .app (.app (.app (.val bPt) v4) (.app (.val (opMUnpair1 hC hA)) v1))
          (.app (.val (opMUnpair2 hC hA)) v1)
        .app (.val (opNot01 hC hA)) (.app (.app (.val (opAnd01 hC hA))
          (.app (.app (.app (.app (.app (.val vAt) (.there v4)) v4) v3)
            (.app (.app (.val (opAdd hA)) v2) (.val (M.ofNat 1)))) .here))
          (.app (.app (.app (.val dBool) prevP) xCand)
            (.app (.app (.val (opAdd hA)) v2) (.val (M.ofNat 6)))))
      let candIdx := .app (.app (.val (opBddMin hC hA)) candPred)
        (.app (.val lenSeq) (.app (.app (.val bMod) v3) m1))
      let candPt := .app (.app (.app (.val bPt) v3) m1) candIdx
      let dVal := .app (.app (.app (.val (X.opDNum hC hA)) prevPt) candPt)
        (.app (.app (.val (opAdd hA)) v1) (.val (M.ofNat 8)))
      .app (.app (.app (.val (opIte01 hC hA))
        (.app (.app (.val (opLeInd hA)) dVal) (.val (M.ofNat 40))))
        (.app (.app (.val (opMPair hC hA)) m1) candIdx)) .here
  (lam hC <| lam hC <| lam hC <|
    .app (.app (.val (opNatRec0 hA)) (.app (.app (.val (opMPair hC hA)) (.val (M.ofNat 0)))
      initIdx)) step).compile

private noncomputable def opInvPtSeq :
    M.carrier (((.base ⇒ .base) ⇒ (.base ⇒ .base)) ⇒ (.base ⇒ .base) ⇒ (.base ⇒ .base) ⇒
      .base ⇒ .base ⇒ .base) :=
  let stOp := opInvState X hC hA E lenSeq ptNet
  let bPt := opBoostPt hC hA ptNet
  (lam hC <| lam hC <| lam hC <| lam hC <|
    let st := .app (.app (.app (.app (.val stOp) v3) v2) v1) .here
    .app (.app (.app (.val bPt) v2) (.app (.val (opMUnpair1 hC hA)) st))
      (.app (.val (opMUnpair2 hC hA)) st)).compile

private noncomputable def preimageSelOp :
    M.carrier (((.base ⇒ .base) ⇒ (.base ⇒ .base)) ⇒ (.base ⇒ .base) ⇒ (.base ⇒ .base) ⇒
      (.base ⇒ .base)) :=
  let rOp := rangeCharOp X hC hA E lenSeq ptNet
  let pSeq := opInvPtSeq X hC hA E lenSeq ptNet
  (lam hC <| lam hC <| lam hC <|
    .app (.app (.app (.val (opItePt hC hA)) (.app (.app (.app (.val rOp) v2) v1) .here))
      (.app (.val (X.limPointOp hC hA)) (.app (.app (.app (.val pSeq) v2) v1) .here)))
      .here).compile

end PreimageConstruction

/-- Strengthened form of Lemma 6.4 providing a pre-image selector $I$ on any
compact coded complete separable metric space $X$ that:
1. always maps points of $X$ to points of $X$ for arbitrary inputs `(f, h)`;
2. satisfies `IsPreimageSelector X I`;
3. satisfies `X.IsMap X (M.app (M.app I f) h)` whenever `X.IsInj X f` and
   `X.IsModulusUniformCont X f h` (used in Lemma 6.7). -/
theorem exists_map_preimageSelector_of_modelsExists2 {M : TypeStructure} (hRCA : M.IsRCA0Omega)
    (hEx : M.ModelsExists2) {X : CodedCSMS M} (hCmp : X.IsCompact) :
    ∃ I : M.carrier (((.base ⇒ .base) ⇒ (.base ⇒ .base)) ⇒
        (.base ⇒ .base) ⇒ (.base ⇒ .base) ⇒ (.base ⇒ .base)),
      (∀ f h y, X.IsPoint y → X.IsPoint (M.app (M.app (M.app I f) h) y)) ∧
      IsPreimageSelector X I ∧
      ∀ f h, X.IsInj X f → X.IsModulusUniformCont X f h → X.IsMap X (M.app (M.app I f) h) := by
  classical
  let hC := hRCA.1
  let hA := hRCA.2.1
  have hQF := hRCA.2.2.1
  have hI0 : ModelsISigma 0 M.natCarrier M.omegaModel := hRCA.modelsRCA0.1.1
  obtain ⟨E, hE⟩ := hEx
  have hEx' : M.ModelsExists2 := ⟨E, hE⟩
  obtain ⟨lenSeq, ptNet, hWit⟩ := (X.isCompact_iff).mp hCmp
  have hWit' := (X.isCompactWitness_iff).mp hWit
  let I := preimageSelOp X hC hA E lenSeq ptNet
  let R := rangeCharOp X hC hA E lenSeq ptNet
  have hR_spec : IsRangeCharFunctional X R := (rangeCharOp_spec hRCA hE hWit).2
  let stOp := opInvState X hC hA E lenSeq ptNet
  let pSeq := opInvPtSeq X hC hA E lenSeq ptNet
  let vAt := opValidAt X hC hA E lenSeq ptNet
  let bMod := opBoostMod hC hA
  let bPt := opBoostPt hC hA ptNet
  let dBool := opDistLtPow2Bool X hC hA E
  have hst_zero (f : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base)))
      (h y : M.carrier (.base ⇒ .base)) :
      let initP : M.carrier (.base ⇒ .base) :=
        (lam hC <| .app (.val (opNot01 hC hA))
          (.app (.app (.app (.app (.app (.val vAt) (.val f)) (.val h)) (.val y))
            (.val (M.ofNat 0))) .here)).compile
      M.evalNat1 (M.app (M.app (M.app stOp f) h) y) 0 =
        mPair 0 (M.toNat (M.app (M.app (opBddMin hC hA) initP)
          (M.ofNat (M.evalNat1 lenSeq (M.evalNat1 (M.app bMod h) 0))))) := by
    intro initP
    conv_lhs => rw [M.evalNat1_def]
    simp only [stOp, opInvState, compile_lam3, eval_app, eval_val, eval_v1, eval_opNatRec0_zero,
      app_base_b (M.app (opBoostMod hC hA) h), app_base_b lenSeq]
    have hinit_eq : (lam hC
        (Γ := [.base ⇒ .base, .base ⇒ .base, (.base ⇒ .base) ⇒ (.base ⇒ .base)]) <|
        .app (.val (opNot01 hC hA))
          (.app (.app (.app (.app (.app (.val vAt) v3) v2) v1) (.val (M.ofNat 0))) .here)).eval
        (y, h, f, PUnit.unit) = initP := by
      refine M.ext_app fun u ↦ ?_
      simp only [initP, compile_lam, eval_lam, eval_app, eval_val, eval_here, eval_v1, eval_v2,
        eval_v3]
    rw [hinit_eq, app_nat2 (app_opMPair hC hA hQF)]
    simp only [M.toNat_ofNat]
    rfl
  have hst_succ (f : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base)))
      (h y : M.carrier (.base ⇒ .base)) (m : M.natCarrier) :
      let stM := M.evalNat1 (M.app (M.app (M.app stOp f) h) y) m
      let prevPt := M.app (M.app ptNet (M.ofNat (mUnpair2 stM)))
        (M.ofNat (M.evalNat1 (M.app bMod h) (mUnpair1 stM)))
      let candP : M.carrier (.base ⇒ .base) :=
        (lam hC <|
          let xCand := .app (.app (.app (.val bPt) (.val h)) (.val (M.ofNat (m + 1)))) .here
          .app (.val (opNot01 hC hA)) (.app (.app (.val (opAnd01 hC hA))
            (.app (.app (.app (.app (.app (.val vAt) (.val f)) (.val h)) (.val y))
              (.val (M.ofNat (m + 1)))) .here))
            (.app (.app (.app (.val dBool) (.val prevPt)) xCand) (.val (M.ofNat (m + 6)))))).compile
      let cIdx := M.toNat (M.app (M.app (opBddMin hC hA) candP)
        (M.ofNat (M.evalNat1 lenSeq (M.evalNat1 (M.app bMod h) (m + 1)))))
      let cPt := M.app (M.app ptNet (M.ofNat cIdx))
        (M.ofNat (M.evalNat1 (M.app bMod h) (m + 1)))
      M.evalNat1 (M.app (M.app (M.app stOp f) h) y) (m + 1) =
        if X.dNum prevPt cPt (m + 8) ≤ 40 then mPair (m + 1) cIdx else stM := by
    intro stM prevPt candP cIdx cPt
    let stepEnv := (lam hC (Γ := [.base ⇒ .base, .base ⇒ .base,
        (.base ⇒ .base) ⇒ (.base ⇒ .base)]) <| lam hC <|
      let m1 := .app (.app (.val (opAdd hA)) v1) (.val (M.ofNat 1))
      let pPt := .app (.app (.app (.val bPt) v3) (.app (.val (opMUnpair1 hC hA)) .here))
        (.app (.val (opMUnpair2 hC hA)) .here)
      let candPred := lam hC <|
        let xCand := .app (.app (.app (.val bPt) v4) (.app (.app (.val (opAdd hA)) v2)
          (.val (M.ofNat 1)))) .here
        let prevP := .app (.app (.app (.val bPt) v4) (.app (.val (opMUnpair1 hC hA)) v1))
          (.app (.val (opMUnpair2 hC hA)) v1)
        .app (.val (opNot01 hC hA)) (.app (.app (.val (opAnd01 hC hA))
          (.app (.app (.app (.app (.app (.val vAt) (.there v4)) v4) v3)
            (.app (.app (.val (opAdd hA)) v2) (.val (M.ofNat 1)))) .here))
          (.app (.app (.app (.val dBool) prevP) xCand)
            (.app (.app (.val (opAdd hA)) v2) (.val (M.ofNat 6)))))
      let candIdx := .app (.app (.val (opBddMin hC hA)) candPred)
        (.app (.val lenSeq) (.app (.app (.val bMod) v3) m1))
      let candPt := .app (.app (.app (.val bPt) v3) m1) candIdx
      let dVal := .app (.app (.app (.val (X.opDNum hC hA)) pPt) candPt)
        (.app (.app (.val (opAdd hA)) v1) (.val (M.ofNat 8)))
      .app (.app (.app (.val (opIte01 hC hA))
        (.app (.app (.val (opLeInd hA)) dVal) (.val (M.ofNat 40))))
        (.app (.app (.val (opMPair hC hA)) m1) candIdx)) .here).eval (y, h, f, PUnit.unit)
    have hrec : M.app (M.app (M.app (M.app stOp f) h) y) (M.ofNat (m + 1)) =
        M.app (M.app stepEnv (M.ofNat m)) (M.ofNat stM) := by
      have hcur : M.app (M.app (M.app (M.app stOp f) h) y) (M.ofNat m) = M.ofNat stM :=
        (M.ofNat_toNat _).symm
      conv_lhs =>
        simp only [stOp, opInvState, compile_lam3, eval_app, eval_val]
        rw [eval_opNatRec0_succ]
      rw [← hcur]; simp only [stOp, opInvState, compile_lam3, eval_app, eval_val]; rfl
    conv_lhs => rw [M.evalNat1_def, hrec]
    simp only [stepEnv, eval_lam, eval_app, eval_val, eval_here, eval_v1, eval_v3,
      app_opAdd, app_opMUnpair1 hC hA hQF hI0, app_opMUnpair2 hC hA hQF hI0,
      app_base_b (M.app bMod h), app_base_b lenSeq, M.toNat_ofNat]
    have hprev_eq : M.app (M.app (M.app bPt h) (M.ofNat (mUnpair1 stM))) (M.ofNat (mUnpair2 stM)) =
        prevPt := app_opBoostPt hC hA ptNet h _ _
    have hcandP_eq : (lam hC (Γ := [.base, .base, .base ⇒ .base, .base ⇒ .base,
        (.base ⇒ .base) ⇒ (.base ⇒ .base)]) <|
        let xCand := .app (.app (.app (.val bPt) v4) (.app (.app (.val (opAdd hA)) v2)
          (.val (M.ofNat 1)))) .here
        let prevP := .app (.app (.app (.val bPt) v4) (.app (.val (opMUnpair1 hC hA)) v1))
          (.app (.val (opMUnpair2 hC hA)) v1)
        .app (.val (opNot01 hC hA)) (.app (.app (.val (opAnd01 hC hA))
          (.app (.app (.app (.app (.app (.val vAt) (.there v4)) v4) v3)
            (.app (.app (.val (opAdd hA)) v2) (.val (M.ofNat 1)))) .here))
          (.app (.app (.app (.val dBool) prevP) xCand)
            (.app (.app (.val (opAdd hA)) v2) (.val (M.ofNat 6)))))).eval
        (M.ofNat stM, M.ofNat m, y, h, f, PUnit.unit) = candP := by
      refine M.ext_app fun u ↦ ?_
      simp only [candP, compile_lam, eval_lam, eval_app, eval_val, eval_here, eval_v1, eval_v2,
        eval_v3, eval_v4, CombTerm.eval_there, app_opAdd,
        app_opMUnpair1 hC hA hQF hI0, app_opMUnpair2 hC hA hQF hI0, hprev_eq]
    rw [hprev_eq, hcandP_eq, show M.app (M.app (opBddMin hC hA) candP)
        (M.ofNat (M.evalNat1 lenSeq (M.evalNat1 (M.app bMod h) (m + 1)))) = M.ofNat cIdx from
      (M.ofNat_toNat _).symm,
      show M.app (M.app (M.app bPt h) (M.ofNat (m + 1))) (M.ofNat cIdx) = cPt from
        app_opBoostPt hC hA ptNet h (m + 1) cIdx,
      ofNat_toNat_eq _ _ (X.toNat_app_opDNum hC hA prevPt cPt (m + 8)),
      app_opMPair hC hA hQF, app_opLeInd_b, app_opIte01_b]
    simp only [M.toNat_ofNat]
    change (if (if X.dNum prevPt cPt (m + 8) ≤ 40 then 1 else 0) = 0 then stM
      else mPair (m + 1) cIdx) = _
    split_ifs <;> simp_all
  have hpSeq_app (f : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base)))
      (h y : M.carrier (.base ⇒ .base)) (m : M.natCarrier) :
      let stM := M.evalNat1 (M.app (M.app (M.app stOp f) h) y) m
      M.app (M.app (M.app (M.app pSeq f) h) y) (M.ofNat m) =
        M.app (M.app ptNet (M.ofNat (mUnpair2 stM)))
          (M.ofNat (M.evalNat1 (M.app bMod h) (mUnpair1 stM))) := by
    intro stM
    dsimp only [pSeq]
    rw [opInvPtSeq, compile_lam4]
    simp only [eval_app, eval_val, eval_here, eval_v1, eval_v2, eval_v3]
    rw [show M.app (M.app (M.app (M.app stOp f) h) y) (M.ofNat m) = M.ofNat stM from
      (M.ofNat_toNat _).symm, app_opMUnpair1 hC hA hQF hI0, app_opMUnpair2 hC hA hQF hI0]
    exact app_opBoostPt hC hA ptNet h _ _
  have hst_inv (f : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base)))
      (h y : M.carrier (.base ⇒ .base)) (m : M.natCarrier) :
      let stM := M.evalNat1 (M.app (M.app (M.app stOp f) h) y) m
      mUnpair2 stM ≤ M.evalNat1 lenSeq (M.evalNat1 (M.app bMod h) (mUnpair1 stM)) := by
    let stFun := M.app (M.app (M.app stOp f) h) y
    let chk := (lam hC <| .app (.app (.val (opLeInd hA))
      (.app (.val (opMUnpair2 hC hA)) (.app (.val stFun) .here)))
      (.app (.val lenSeq) (.app (.val (M.app bMod h))
        (.app (.val (opMUnpair1 hC hA)) (.app (.val stFun) .here))))).compile
    have hchk (t : M.natCarrier) : M.evalNat1 chk t =
        if mUnpair2 (M.evalNat1 stFun t) ≤
            M.evalNat1 lenSeq (M.evalNat1 (M.app bMod h) (mUnpair1 (M.evalNat1 stFun t)))
        then 1 else 0 := by
      conv_lhs => rw [M.evalNat1_def]
      simp only [chk, compile_lam, eval_app, eval_val, eval_here, app_base_b stFun,
        app_nat1 (app_opMUnpair1 hC hA hQF hI0), app_nat1 (app_opMUnpair2 hC hA hQF hI0),
        app_base_b (M.app bMod h), app_base_b lenSeq, app_opLeInd_b, M.toNat_ofNat]
    refine hQF.ind_bool hC hA chk (fun t ↦ by rw [hchk]; split_ifs <;> simp [zero_le])
      (fun t ↦ mUnpair2 (M.evalNat1 stFun t) ≤
        M.evalNat1 lenSeq (M.evalNat1 (M.app bMod h) (mUnpair1 (M.evalNat1 stFun t))))
      (fun t ↦ by rw [hchk]; split_ifs with hc <;> simp [hc]) ?_ (fun t ih ↦ ?_) m
    · dsimp only [stFun]; rw [hst_zero f h y, mUnpair1_mPair hI0, mUnpair2_mPair hI0]
      exact (opBddMin_spec hC hA hQF _ _).1
    · dsimp only [stFun] at ih ⊢; rw [hst_succ f h y t]
      split_ifs
      · rw [mUnpair1_mPair hI0, mUnpair2_mPair hI0]; exact (opBddMin_spec hC hA hQF _ _).1
      · exact ih
  have hlim_pt (f : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base)))
      (h y : M.carrier (.base ⇒ .base)) :
      let P := M.app (M.app (M.app pSeq f) h) y
      X.IsPoint (M.app (X.limPointOp hC hA) P) ∧
        X.TendstoMetric P (M.app (X.limPointOp hC hA) P) := by
    intro P
    have hP_pt (m : M.natCarrier) : X.IsPoint (M.app P (M.ofNat m)) := by
      dsimp only [P]; rw [hpSeq_app]; exact hWit'.1 _ _ (hst_inv f h y m)
    have hP_step (m : M.natCarrier) :
        X.dNum (M.app P (M.ofNat m)) (M.app P (M.ofNat (m + 1))) (m + 8) ≤ 40 := by
      dsimp only [P]; rw [hpSeq_app f h y m, hpSeq_app f h y (m + 1), hst_succ f h y m]
      split_ifs with hd
      · simpa only [mUnpair1_mPair hI0, mUnpair2_mPair hI0] using hd
      · rw [X.dNum_self (hpSeq_app f h y m ▸ hP_pt m)]; exact zero_le
    exact X.isPoint_and_tendsto_limPointOp hC hA hP_pt
      (dNum_le_telescope X hC hA hQF hP_pt hP_step)
  have hI_split (f : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base)))
      (h y : M.carrier (.base ⇒ .base)) :
      M.app (M.app (M.app I f) h) y =
        if M.toNat (M.app (M.app (M.app R f) h) y) = 0 then y
        else M.app (X.limPointOp hC hA) (M.app (M.app (M.app pSeq f) h) y) := by
    simp only [I, preimageSelOp, compile_lam3, eval_app, eval_val, eval_here, eval_v1, eval_v2]
    split_ifs with hr
    · exact app_opItePt_of_eq_zero hC hA hr _ _
    · exact app_opItePt_of_ne_zero hC hA hr _ _
  have hI_pt_all (f : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base)))
      (h y : M.carrier (.base ⇒ .base)) (hy : X.IsPoint y) :
      X.IsPoint (M.app (M.app (M.app I f) h) y) := by
    rw [hI_split]; split_ifs <;> [exact hy; exact (hlim_pt f h y).1]
  have hvalid_of_preimage (f : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base)))
      (h y t : M.carrier (.base ⇒ .base)) (hMap : X.MapsPoints X f)
      (hMod : X.IsModulusUniformCont X f h) (hy : X.IsPoint y) (ht : X.IsPoint t)
      (hft : X.PointEq (M.app f t) y) (m : M.natCarrier) :
      ∃ i ≤ M.evalNat1 lenSeq (M.evalNat1 (M.app bMod h) m),
        X.DistLtPow2 (M.app (M.app ptNet (M.ofNat i))
          (M.ofNat (M.evalNat1 (M.app bMod h) m))) t (M.evalNat1 (M.app bMod h) m) ∧
        M.toNat (M.app (M.app (M.app (M.app (M.app vAt f) h) y) (M.ofNat m)) (M.ofNat i)) = 1 := by
    let hP := M.app bMod h
    have hMap' := (X.mapsPoints_iff X).mp hMap
    have hMod' := (X.isModulusUniformCont_iff X).mp hMod
    have hhP_mod (r : M.natCarrier) : M.evalNat1 h (r + 1) ≤ M.evalNat1 hP r := by
      dsimp only [hP, bMod]; rw [evalNat1_app_opBoostMod]; exact le_max_left _ _
    have hhP_10 (r : M.natCarrier) : r + 10 ≤ M.evalNat1 hP r := by
      dsimp only [hP, bMod]; rw [evalNat1_app_opBoostMod]; exact le_max_right _ _
    obtain ⟨i, hi_le, hid⟩ := hWit'.2 t ht (M.evalNat1 hP m)
    refine ⟨i, hi_le, hid, (opValidAt_spec X hC hA E lenSeq ptNet hQF hE f h y m i).2.mpr ⟨?_, ?_⟩⟩
    · exact X.distLtPow2_triangle (hMap' _ (hWit'.1 _ _ hi_le)) (hMap' t ht) hy
        (hMod' (m + 1) _ t (hWit'.1 _ _ hi_le) ht (X.distLtPow2_mono (hhP_mod m) hid))
        ((X.pointEq_iff).mp hft (m + 1))
    · intro s
      set j := m + 1 + s
      obtain ⟨k, hk_le, hkd⟩ := hWit'.2 t ht (M.evalNat1 hP j)
      refine ⟨k, hk_le, X.distLtPow2_triangle (hMap' _ (hWit'.1 _ _ hk_le)) (hMap' t ht) hy
        (hMod' (j + 1) _ t (hWit'.1 _ _ hk_le) ht (X.distLtPow2_mono (hhP_mod j) hkd))
        ((X.pointEq_iff).mp hft (j + 1)), ?_⟩
      have hm8_j : m + 8 ≤ M.evalNat1 hP j :=
        le_trans (by dsimp only [j]; rw [show m + 1 + s + 10 = (m + 8) + (s + 3) by ring]
                     exact le_self_add) (hhP_10 j)
      have hm8_m : m + 8 ≤ M.evalNat1 hP m :=
        le_trans (by rw [show m + 10 = (m + 8) + 2 by ring]; exact le_self_add) (hhP_10 m)
      exact X.distLtPow2_triangle (hWit'.1 _ _ hk_le) ht (hWit'.1 _ _ hi_le)
        ((show (m + 7) + 1 = m + 8 by ring) ▸ X.distLtPow2_mono hm8_j hkd)
        (X.distLtPow2_symm (hWit'.1 _ _ hi_le) ht
          ((show (m + 7) + 1 = m + 8 by ring) ▸ X.distLtPow2_mono hm8_m hid))
  have hI_sel : IsPreimageSelector X I := by
    intro f h hMap hMod
    refine ⟨(X.mapsPoints_iff X).mpr fun y hy ↦ hI_pt_all f h y hy,
      fun y hy ⟨t₀, ht₀, hft₀⟩ ↦ ?_⟩
    have hR1 : M.toNat (M.app (M.app (M.app R f) h) y) = 1 :=
      (hR_spec f h hMap hMod y hy).2.mpr ⟨t₀, ht₀, hft₀⟩
    rw [hI_split, ite_eq_right (hR1 ▸ one_ne_zero)]
    let stFun := M.app (M.app (M.app stOp f) h) y
    let P := M.app (M.app (M.app pSeq f) h) y
    let chkInv : M.carrier (.base ⇒ .base) :=
      (lam hC <| .app (.app (.val (opAnd01 hC hA))
        (.app (.app (.val (opEqInd hA)) (.app (.val (opMUnpair1 hC hA))
          (.app (.val stFun) .here))) .here))
        (.app (.app (.app (.app (.app (.val vAt) (.val f)) (.val h)) (.val y)) .here)
          (.app (.val (opMUnpair2 hC hA)) (.app (.val stFun) .here)))).compile
    have hchkInv (m : M.natCarrier) :
        M.evalNat1 chkInv m ≤ 1 ∧
          (M.evalNat1 chkInv m = 1 ↔
            mUnpair1 (M.evalNat1 stFun m) = m ∧
            M.toNat (M.app (M.app (M.app (M.app (M.app vAt f) h) y) (M.ofNat m))
              (M.ofNat (mUnpair2 (M.evalNat1 stFun m)))) = 1) := by
      set stM := M.evalNat1 stFun m
      set a := M.toNat (M.app (M.app (opEqInd hA) (M.ofNat (mUnpair1 stM))) (M.ofNat m))
      set b := M.toNat (M.app (M.app (M.app (M.app (M.app vAt f) h) y) (M.ofNat m))
        (M.ofNat (mUnpair2 stM)))
      have hchk_ev : M.evalNat1 chkInv m =
          M.toNat (M.app (M.app (opAnd01 hC hA) (M.ofNat a)) (M.ofNat b)) := by
        conv_lhs => rw [M.evalNat1_def]
        have hst_rw : M.app stFun (M.ofNat m) = M.ofNat stM := (M.ofNat_toNat _).symm
        simp only [chkInv, compile_lam, eval_app, eval_val, eval_here, hst_rw,
          app_opMUnpair1 hC hA hQF hI0, app_opMUnpair2 hC hA hQF hI0]
        rw [show M.app (M.app (opEqInd hA) (M.ofNat (mUnpair1 stM))) (M.ofNat m) = M.ofNat a from
            (M.ofNat_toNat _).symm,
          show M.app (M.app (M.app (M.app (M.app vAt f) h) y) (M.ofNat m))
            (M.ofNat (mUnpair2 stM)) = M.ofNat b from (M.ofNat_toNat _).symm]
      rw [hchk_ev]
      refine ⟨toNat_app_opAnd01_le hC hA a b, (toNat_app_opAnd01_eq_one_iff hC hA a b).trans ?_⟩
      have hb_le := (opValidAt_spec X hC hA E lenSeq ptNet hQF hE f h y m (mUnpair2 stM)).1
      have ha_ne : a ≠ 0 ↔ a = 1 :=
        ⟨eq_one_of_le_one_of_ne_zero (eval_opEqInd_le hA _ _), fun h1 ↦ h1 ▸ one_ne_zero⟩
      have hb_ne : b ≠ 0 ↔ b = 1 :=
        ⟨eq_one_of_le_one_of_ne_zero hb_le, fun h1 ↦ h1 ▸ one_ne_zero⟩
      exact and_congr (ha_ne.trans (eval_opEqInd_eq_one_iff hA _ _)) hb_ne
    have hall_inv : ∀ m : M.natCarrier,
        mUnpair1 (M.evalNat1 stFun m) = m ∧
        M.toNat (M.app (M.app (M.app (M.app (M.app vAt f) h) y) (M.ofNat m))
          (M.ofNat (mUnpair2 (M.evalNat1 stFun m)))) = 1 := by
      refine hQF.ind_bool hC hA chkInv (fun m ↦ (hchkInv m).1) _ (fun m ↦ (hchkInv m).2) ?_ ?_
      · dsimp only [stFun]; rw [hst_zero f h y, mUnpair1_mPair hI0, mUnpair2_mPair hI0]
        refine ⟨rfl, ?_⟩
        let initP : M.carrier (.base ⇒ .base) :=
          (lam hC <| .app (.val (opNot01 hC hA))
            (.app (.app (.app (.app (.app (.val vAt) (.val f)) (.val h)) (.val y))
              (.val (M.ofNat 0))) .here)).compile
        have hinit_iff (i : M.natCarrier) : M.evalNat1 initP i = 0 ↔
            M.toNat (M.app (M.app (M.app (M.app (M.app vAt f) h) y) (M.ofNat 0))
              (M.ofNat i)) = 1 := by
          conv_lhs => rw [M.evalNat1_def]
          simp only [initP, compile_lam, eval_app, eval_val, eval_here]
          set vVal := M.toNat (M.app (M.app (M.app (M.app (M.app vAt f) h) y) (M.ofNat 0))
            (M.ofNat i))
          rw [show M.app (M.app (M.app (M.app (M.app vAt f) h) y) (M.ofNat 0))
              (M.ofNat i) = M.ofNat vVal from (M.ofNat_toNat _).symm,
            ← M.evalNat1_def, evalNat1_opNot01_eq_zero_iff]
          exact ⟨eq_one_of_le_one_of_ne_zero
            (opValidAt_spec X hC hA E lenSeq ptNet hQF hE f h y 0 i).1, fun h1 ↦ h1 ▸ one_ne_zero⟩
        obtain ⟨i₀, hi₀_le, _, hi₀_v⟩ := hvalid_of_preimage f h y t₀ hMap hMod hy ht₀ hft₀ 0
        exact (hinit_iff _).mp ((opBddMin_spec hC hA hQF initP _).2.2.1.mpr
          ⟨i₀, hi₀_le, (hinit_iff i₀).mpr hi₀_v⟩)
      · intro m ⟨ih_st, ih_v⟩
        dsimp only [stFun] at ih_st ih_v ⊢
        set stM := M.evalNat1 (M.app (M.app (M.app stOp f) h) y) m
        let hP := M.app bMod h
        let prevPt := M.app (M.app ptNet (M.ofNat (mUnpair2 stM)))
          (M.ofNat (M.evalNat1 hP (mUnpair1 stM)))
        have hprev_pt : X.IsPoint prevPt := hWit'.1 _ _ (hst_inv f h y m)
        have hv_m := (opValidAt_spec X hC hA E lenSeq ptNet hQF hE f h y m (mUnpair2 stM)).2.mp ih_v
        have hprev_eq : M.app (M.app ptNet (M.ofNat (mUnpair2 stM)))
            (M.ofNat (M.evalNat1 hP m)) = prevPt := by dsimp only [prevPt]; rw [ih_st]
        rw [hprev_eq] at hv_m
        let subIdx : M.carrier (.base ⇒ .base) :=
          (lam hC <|
            let jT := .app (.app (.val (opAdd hA)) (.val (M.ofNat (m + 1)))) .here
            let missK := lam hC <|
              let jT' := .app (.app (.val (opAdd hA)) (.val (M.ofNat (m + 1)))) v1
              let xkj := .app (.app (.app (.val bPt) (.val h)) jT') .here
              .app (.val (opNot01 hC hA)) (.app (.app (.val (opAnd01 hC hA))
                (.app (.app (.app (.val dBool) (.app (.val f) xkj)) (.val y)) jT'))
                (.app (.app (.app (.val dBool) xkj) (.val prevPt)) (.val (M.ofNat (m + 7)))))
            .app (.app (.val (opBddMin hC hA)) missK)
              (.app (.val lenSeq) (.app (.val hP) jT))).compile
        let Tseq : M.carrier (.base ⇒ .base ⇒ .base) :=
          (lam hC <| .app (.app (.val ptNet) (.app (.val subIdx) .here))
            (.app (.val hP) (.app (.app (.val (opAdd hA)) (.val (M.ofNat (m + 1)))) .here))).compile
        have hTseq_app (s : M.natCarrier) : M.app Tseq (M.ofNat s) =
            M.app (M.app ptNet (M.ofNat (M.evalNat1 subIdx s)))
              (M.ofNat (M.evalNat1 hP (m + 1 + s))) := by
          simp only [Tseq, compile_lam, eval_app, eval_val, eval_here, app_base_b subIdx, app_opAdd,
            app_base_b hP, M.toNat_ofNat]
        have hTseq_spec (s : M.natCarrier) :
            M.evalNat1 subIdx s ≤ M.evalNat1 lenSeq (M.evalNat1 hP (m + 1 + s)) ∧
              X.DistLtPow2 (M.app f (M.app Tseq (M.ofNat s))) y (m + 1 + s) ∧
              X.DistLtPow2 (M.app Tseq (M.ofNat s)) prevPt (m + 7) := by
          set j := m + 1 + s
          let missS : M.carrier (.base ⇒ .base) :=
            (lam hC <|
              let xkj := .app (.app (.app (.val bPt) (.val h)) (.val (M.ofNat j))) .here
              .app (.val (opNot01 hC hA)) (.app (.app (.val (opAnd01 hC hA))
                (.app (.app (.app (.val dBool) (.app (.val f) xkj)) (.val y)) (.val (M.ofNat j))))
                (.app (.app (.app (.val dBool) xkj) (.val prevPt))
                  (.val (M.ofNat (m + 7)))))).compile
          have hmiss_iff (k : M.natCarrier) : M.evalNat1 missS k = 0 ↔
              X.DistLtPow2 (M.app f (M.app (M.app ptNet (M.ofNat k))
                (M.ofNat (M.evalNat1 hP j)))) y j ∧
              X.DistLtPow2 (M.app (M.app ptNet (M.ofNat k)) (M.ofNat (M.evalNat1 hP j)))
                prevPt (m + 7) := by
            set xkj := M.app (M.app ptNet (M.ofNat k)) (M.ofNat (M.evalNat1 hP j))
            conv_lhs => rw [M.evalNat1_def]
            simp only [missS, compile_lam, eval_app, eval_val, eval_here,
              show M.app (M.app (M.app bPt h) (M.ofNat j)) (M.ofNat k) = xkj from
                app_opBoostPt hC hA ptNet h j k]
            set a := M.toNat (M.app (M.app (M.app dBool (M.app f xkj)) y) (M.ofNat j))
            set b := M.toNat (M.app (M.app (M.app dBool xkj) prevPt) (M.ofNat (m + 7)))
            rw [show M.app (M.app (M.app dBool (M.app f xkj)) y) (M.ofNat j) = M.ofNat a from
                (M.ofNat_toNat _).symm,
              show M.app (M.app (M.app dBool xkj) prevPt) (M.ofNat (m + 7)) = M.ofNat b from
                (M.ofNat_toNat _).symm,
              ← M.ofNat_toNat (M.app (M.app (opAnd01 hC hA) (M.ofNat a)) (M.ofNat b)),
              ← M.evalNat1_def, evalNat1_opNot01_eq_zero_iff]
            have ha := opDistLtPow2Bool_spec X hC hA hE (M.app f xkj) y j
            have hb := opDistLtPow2Bool_spec X hC hA hE xkj prevPt (m + 7)
            rw [show (M.toNat (M.app (M.app (opAnd01 hC hA) (M.ofNat a)) (M.ofNat b)) ≠ 0) ↔
                M.toNat (M.app (M.app (opAnd01 hC hA) (M.ofNat a)) (M.ofNat b)) = 1 from
              ⟨eq_one_of_le_one_of_ne_zero (toNat_app_opAnd01_le hC hA a b),
                fun h1 ↦ h1 ▸ one_ne_zero⟩, toNat_app_opAnd01_eq_one_iff]
            have ha_ne : a ≠ 0 ↔ a = 1 :=
              ⟨eq_one_of_le_one_of_ne_zero ha.1, fun h1 ↦ h1 ▸ one_ne_zero⟩
            have hb_ne : b ≠ 0 ↔ b = 1 :=
              ⟨eq_one_of_le_one_of_ne_zero hb.1, fun h1 ↦ h1 ▸ one_ne_zero⟩
            exact and_congr (ha_ne.trans ha.2) (hb_ne.trans hb.2)
          have hsub_eq : M.evalNat1 subIdx s =
              M.toNat (M.app (M.app (opBddMin hC hA) missS)
                (M.ofNat (M.evalNat1 lenSeq (M.evalNat1 hP j)))) := by
            conv_lhs => rw [M.evalNat1_def]
            simp only [subIdx, j, compile_lam, eval_app, eval_val, eval_here, app_opAdd,
              app_base_b hP, app_base_b lenSeq, M.toNat_ofNat]
            congr 3; refine M.ext_app fun u ↦ ?_
            simp only [missS, j, compile_lam, eval_lam, eval_app, eval_val, eval_here, eval_v1,
              app_opAdd]
          obtain ⟨hle, _, hiff, _⟩ := opBddMin_spec hC hA hQF missS
            (M.evalNat1 lenSeq (M.evalNat1 hP j))
          obtain ⟨k₀, hk₀_le, hk₀_d⟩ := hv_m.2 s
          rw [hTseq_app, hsub_eq]
          exact ⟨hle, (hmiss_iff _).mp (hiff.mpr ⟨k₀, hk₀_le, (hmiss_iff k₀).mpr hk₀_d⟩)⟩
        have hTseq_pt (s : M.natCarrier) : X.IsPoint (M.app Tseq (M.ofNat s)) := by
          rw [hTseq_app]; exact hWit'.1 _ _ (hTseq_spec s).1
        obtain ⟨π, Tseq', tStar, hmono, hTseq'_eq, htStar, hT⟩ :=
          PaperLib.TypeStructure.CodedCSMS.exists_tendstoMetric_subseq_of_isCompact
            hRCA hEx' hCmp hTseq_pt
        have hftStar : X.PointEq (M.app f tStar) y :=
          pointEq_of_seqCont_approx (hMod.isCont hMap).isSeqCont
            (fun r ↦ hTseq'_eq r ▸ hTseq_pt _) htStar hy hT fun r ↦ by
            rw [hTseq'_eq]
            exact X.distLtPow2_mono (le_trans (id_le_of_strictMono hRCA hmono r) le_add_self)
              (hTseq_spec (M.evalNat1 π r)).2.1
        have hdist_prev_tStar : X.DistLePow2 prevPt tStar ((m + 6) + 1) :=
          X.distLePow2_symm htStar hprev_pt <|
            PaperLib.TypeStructure.CodedCSMS.distLePow2_limit_of_tendstoMetric X
              (fun r ↦ hTseq'_eq r ▸ hTseq_pt _) htStar hT hprev_pt fun r ↦ by
              rw [hTseq'_eq, show (m + 6) + 1 = m + 7 by ring]
              exact X.distLePow2_of_distLtPow2 (hTseq_pt _) hprev_pt
                (hTseq_spec (M.evalNat1 π r)).2.2
        obtain ⟨i₁, hi₁_le, hi₁_t, hi₁_v⟩ :=
          hvalid_of_preimage f h y tStar hMap hMod hy htStar hftStar (m + 1)
        have hi₁_step : X.DistLtPow2 prevPt
            (M.app (M.app ptNet (M.ofNat i₁)) (M.ofNat (M.evalNat1 hP (m + 1)))) (m + 6) := by
          have hm9 : (m + 6) + 3 ≤ M.evalNat1 hP (m + 1) := by
            dsimp only [hP, bMod]; rw [evalNat1_app_opBoostMod]
            refine le_trans ?_ (le_max_right _ _)
            rw [show m + 1 + 10 = ((m + 6) + 3) + 2 by ring]; exact le_self_add
          exact X.distLtPow2_of_distLePow2_succ_of_distLtPow2_add_three hprev_pt htStar
            (hWit'.1 _ _ hi₁_le) hdist_prev_tStar
            (X.distLtPow2_symm (hWit'.1 _ _ hi₁_le) htStar (X.distLtPow2_mono hm9 hi₁_t))
        let candP : M.carrier (.base ⇒ .base) :=
          (lam hC <|
            let xCand := .app (.app (.app (.val bPt) (.val h)) (.val (M.ofNat (m + 1)))) .here
            .app (.val (opNot01 hC hA)) (.app (.app (.val (opAnd01 hC hA))
              (.app (.app (.app (.app (.app (.val vAt) (.val f)) (.val h)) (.val y))
                (.val (M.ofNat (m + 1)))) .here))
              (.app (.app (.app (.val dBool) (.val prevPt)) xCand)
                (.val (M.ofNat (m + 6)))))).compile
        have hcandP_iff (i : M.natCarrier) : M.evalNat1 candP i = 0 ↔
            M.toNat (M.app (M.app (M.app (M.app (M.app vAt f) h) y) (M.ofNat (m + 1)))
              (M.ofNat i)) = 1 ∧
            X.DistLtPow2 prevPt
              (M.app (M.app ptNet (M.ofNat i)) (M.ofNat (M.evalNat1 hP (m + 1)))) (m + 6) := by
          set xCand := M.app (M.app ptNet (M.ofNat i)) (M.ofNat (M.evalNat1 hP (m + 1)))
          conv_lhs => rw [M.evalNat1_def]
          simp only [candP, compile_lam, eval_app, eval_val, eval_here,
            show M.app (M.app (M.app bPt h) (M.ofNat (m + 1))) (M.ofNat i) = xCand from
              app_opBoostPt hC hA ptNet h (m + 1) i]
          set a := M.toNat (M.app (M.app (M.app (M.app (M.app vAt f) h) y) (M.ofNat (m + 1)))
            (M.ofNat i))
          set b := M.toNat (M.app (M.app (M.app dBool prevPt) xCand) (M.ofNat (m + 6)))
          rw [show M.app (M.app (M.app (M.app (M.app vAt f) h) y) (M.ofNat (m + 1))) (M.ofNat i) =
              M.ofNat a from (M.ofNat_toNat _).symm,
            show M.app (M.app (M.app dBool prevPt) xCand) (M.ofNat (m + 6)) = M.ofNat b from
              (M.ofNat_toNat _).symm,
            ← M.ofNat_toNat (M.app (M.app (opAnd01 hC hA) (M.ofNat a)) (M.ofNat b)),
            ← M.evalNat1_def, evalNat1_opNot01_eq_zero_iff]
          have ha_le := (opValidAt_spec X hC hA E lenSeq ptNet hQF hE f h y (m + 1) i).1
          have hb := opDistLtPow2Bool_spec X hC hA hE prevPt xCand (m + 6)
          rw [show (M.toNat (M.app (M.app (opAnd01 hC hA) (M.ofNat a)) (M.ofNat b)) ≠ 0) ↔
              M.toNat (M.app (M.app (opAnd01 hC hA) (M.ofNat a)) (M.ofNat b)) = 1 from
            ⟨eq_one_of_le_one_of_ne_zero (toNat_app_opAnd01_le hC hA a b),
              fun h1 ↦ h1 ▸ one_ne_zero⟩, toNat_app_opAnd01_eq_one_iff]
          have ha_ne : a ≠ 0 ↔ a = 1 :=
            ⟨eq_one_of_le_one_of_ne_zero ha_le, fun h1 ↦ h1 ▸ one_ne_zero⟩
          have hb_ne : b ≠ 0 ↔ b = 1 :=
            ⟨eq_one_of_le_one_of_ne_zero hb.1, fun h1 ↦ h1 ▸ one_ne_zero⟩
          exact and_congr ha_ne (hb_ne.trans hb.2)
        set cIdx := M.toNat (M.app (M.app (opBddMin hC hA) candP)
          (M.ofNat (M.evalNat1 lenSeq (M.evalNat1 hP (m + 1)))))
        obtain ⟨hcIdx_le, _, hcIdx_iff, _⟩ :=
          opBddMin_spec hC hA hQF candP (M.evalNat1 lenSeq (M.evalNat1 hP (m + 1)))
        obtain ⟨hcIdx_v, hcIdx_step⟩ :=
          (hcandP_iff cIdx).mp (hcIdx_iff.mpr ⟨i₁, hi₁_le, (hcandP_iff i₁).mpr ⟨hi₁_v, hi₁_step⟩⟩)
        have hd40 : X.dNum prevPt
            (M.app (M.app ptNet (M.ofNat cIdx)) (M.ofNat (M.evalNat1 hP (m + 1)))) (m + 8) ≤ 40 :=
          (show (m + 6) + 2 = m + 8 by ring) ▸ le_of_lt
            (dNum_add_two_lt_40_of_distLtPow2 X hprev_pt (hWit'.1 _ _ hcIdx_le) hcIdx_step)
        rw [hst_succ f h y m, ite_eq_left hd40, mUnpair1_mPair hI0, mUnpair2_mPair hI0]
        exact ⟨rfl, hcIdx_v⟩
    obtain ⟨hlim, hT⟩ := hlim_pt f h y
    have hP_pt (m : M.natCarrier) : X.IsPoint (M.app P (M.ofNat m)) := by
      dsimp only [P]; rw [hpSeq_app]; exact hWit'.1 _ _ (hst_inv f h y m)
    refine pointEq_of_seqCont_approx (hMod.isCont hMap).isSeqCont hP_pt hlim hy hT fun m ↦ ?_
    obtain ⟨hm1, hvm⟩ := hall_inv m
    have hv := ((opValidAt_spec X hC hA E lenSeq ptNet hQF hE f h y m
      (mUnpair2 (M.evalNat1 stFun m))).2.mp hvm).1
    dsimp only [P]; rw [hpSeq_app f h y m]; dsimp only [stFun] at hm1 hv; rwa [hm1]
  refine ⟨I, hI_pt_all, hI_sel, fun f h hInj hMod ↦
    (X.isMap_iff X).mpr ⟨(X.mapsPoints_iff X).mpr fun y hy ↦ hI_pt_all f h y hy,
      (X.respectsPointEq_iff X).mpr ?_⟩⟩
  intro y₁ y₂ hy₁ hy₂ hy₁₂
  obtain ⟨hMap0, hInj'⟩ := (X.isInj_iff X).mp hInj
  have hMP := ((X.isMap_iff X).mp hMap0).1
  have hMap := (X.mapsPoints_iff X).mp hMP
  obtain ⟨hR_le₁, hR_iff₁⟩ := hR_spec f h hMP hMod y₁ hy₁
  obtain ⟨hR_le₂, hR_iff₂⟩ := hR_spec f h hMP hMod y₂ hy₂
  by_cases hmem : ∃ p, X.IsPoint p ∧ X.PointEq (M.app f p) y₁
  · obtain ⟨p, hp, hfp₁⟩ := hmem
    have hfp₂ : X.PointEq (M.app f p) y₂ := X.pointEq_trans (hMap p hp) hy₁ hy₂ hfp₁ hy₁₂
    have hR1 : M.toNat (M.app (M.app (M.app R f) h) y₁) = 1 := hR_iff₁.mpr ⟨p, hp, hfp₁⟩
    have hR2 : M.toNat (M.app (M.app (M.app R f) h) y₂) = 1 := hR_iff₂.mpr ⟨p, hp, hfp₂⟩
    have hsel₁ := (hI_sel f h hMP hMod).2 y₁ hy₁ ⟨p, hp, hfp₁⟩
    have hsel₂ := (hI_sel f h hMP hMod).2 y₂ hy₂ ⟨p, hp, hfp₂⟩
    have hp₁ := hI_pt_all f h y₁ hy₁; have hp₂ := hI_pt_all f h y₂ hy₂
    exact hInj' _ _ hp₁ hp₂ (X.pointEq_trans (hMap _ hp₁) hy₁ (hMap _ hp₂) hsel₁
      (X.pointEq_trans hy₁ hy₂ (hMap _ hp₂) hy₁₂ (X.pointEq_symm (hMap _ hp₂) hy₂ hsel₂)))
  · have hmem₂ : ¬ ∃ p, X.IsPoint p ∧ X.PointEq (M.app f p) y₂ := fun ⟨p, hp, hfp₂⟩ ↦
      hmem ⟨p, hp, X.pointEq_trans (hMap p hp) hy₂ hy₁ hfp₂ (X.pointEq_symm hy₁ hy₂ hy₁₂)⟩
    have hR1 : M.toNat (M.app (M.app (M.app R f) h) y₁) = 0 :=
      eq_zero_of_le_one_of_ne_one hR_le₁ (mt hR_iff₁.mp hmem)
    have hR2 : M.toNat (M.app (M.app (M.app R f) h) y₂) = 0 :=
      eq_zero_of_le_one_of_ne_one hR_le₂ (mt hR_iff₂.mp hmem₂)
    rw [hI_split f h y₁, ite_eq_left hR1, hI_split f h y₂, ite_eq_left hR2]
    exact hy₁₂

/-- **Lemma 6.4**: over $\mathsf{RCA}_0^\omega + (\exists^2)$, every compact
coded complete separable metric space $X$ admits a pre-image selector $I$. -/
theorem exists_preimageSelector_of_modelsExists2 {M : TypeStructure} (hRCA : M.IsRCA0Omega)
    (hEx : M.ModelsExists2) {X : CodedCSMS M} (hCmp : X.IsCompact) :
    ∃ I : M.carrier (((.base ⇒ .base) ⇒ (.base ⇒ .base)) ⇒
        (.base ⇒ .base) ⇒ (.base ⇒ .base) ⇒ (.base ⇒ .base)),
      IsPreimageSelector X I :=
  let ⟨I, _, hI, _⟩ := exists_map_preimageSelector_of_modelsExists2 hRCA hEx hCmp; ⟨I, hI⟩

/-- Reversal of Lemma 6.5: a pre-image selector on Cantor space
$2^{\mathbb{N}}$ realizes $\mathsf{LLPO}_{\min}$ and therefore implies Kleene's $(\exists^2)$ over
$\mathsf{RCA}_0^\omega$. -/
theorem modelsExists2_of_cantor_preimageSelector {M : TypeStructure} (hRCA : M.IsRCA0Omega)
    {I : M.carrier (((.base ⇒ .base) ⇒ (.base ⇒ .base)) ⇒
      (.base ⇒ .base) ⇒ (.base ⇒ .base) ⇒ (.base ⇒ .base))}
    (hI : IsPreimageSelector (cantorCSMS hRCA) I) : M.ModelsExists2 := by
  classical
  let hC := hRCA.1
  let hA := hRCA.2.1
  have hQF := hRCA.2.2.1
  have hI0 : ModelsISigma 0 M.natCarrier M.omegaModel := hRCA.modelsRCA0.1.1
  let X := cantorCSMS hRCA
  let rawF : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base) ⇒ (.base ⇒ .base)) :=
    (lam hC <| lam hC <| lam hC <|
      let t := .app (.app (.val (opSub hC hA)) .here) (.val (M.ofNat 1))
      let isPos := .app (.app (.val (opLeInd hA)) (.val (M.ofNat 1))) .here
      let isLeast := .app (.app (.val (opAnd01 hC hA))
        (.app (.val (opNot01 hC hA)) (.app v2 t)))
        (.app (.app (.val (opEqInd hA)) (.app (.app (.val (opBddMin hC hA)) v2) t)) t)
      let b0 := .app v1 (.val (M.ofNat 0))
      let bn := .app v1 .here
      let flipB0 := .app (.app (.val (opSub hC hA)) (.val (M.ofNat 1))) b0
      let flipBn := .app (.app (.val (opSub hC hA)) (.val (M.ofNat 1))) bn
      let caseLeast := .app (.app (.app (.val (opIte01 hC hA))
        (.app (.val (opMod2 hC hA)) t)) flipB0) b0
      let caseOther := .app (.app (.app (.val (opIte01 hC hA)) b0) flipBn) bn
      .app (.app (.app (.val (opIte01 hC hA)) isPos)
        (.app (.app (.app (.val (opIte01 hC hA)) isLeast) caseLeast) caseOther))
        (.val (M.ofNat 0))).compile
  have hrawF_zero (w b : M.carrier (.base ⇒ .base)) :
      M.evalNat1 (M.app (M.app rawF w) b) 0 = 0 := by
    conv_lhs => rw [M.evalNat1_def]
    simp only [rawF, compile_lam3, eval_app, eval_val, eval_here, eval_v1, eval_v2,
      app_opLeInd_b, app_opIte01_b, M.toNat_ofNat]
    have hnot1 : ¬ ((1 : M.natCarrier) ≤ 0) := not_le_of_gt zero_lt_one
    simp [hnot1]
  have hrawF_succ (w b : M.carrier (.base ⇒ .base)) (t : M.natCarrier) :
      M.evalNat1 (M.app (M.app rawF w) b) (t + 1) =
        if M.evalNat1 w t = 0 ∧ (∀ s < t, M.evalNat1 w s ≠ 0) then
          if ExpArith.modM t 2 = 0 then M.evalNat1 b 0 else subM 1 (M.evalNat1 b 0)
        else
          if M.evalNat1 b 0 = 0 then M.evalNat1 b (t + 1) else subM 1 (M.evalNat1 b (t + 1)) := by
    conv_lhs => rw [M.evalNat1_def]
    have ht1 : subM (t + 1) 1 = t := ExpArith.add_subM_cancel_right t 1
    have h1le : (1 : M.natCarrier) ≤ t + 1 := le_add_self
    set minT := M.toNat (M.app (M.app (opBddMin hC hA) w) (M.ofNat t))
    obtain ⟨hmin_le, hmin_lt, hmin_iff, _⟩ := opBddMin_spec hC hA hQF w t
    have hleast_iff : (M.evalNat1 w t = 0 ∧ minT = t) ↔
        (M.evalNat1 w t = 0 ∧ ∀ s < t, M.evalNat1 w s ≠ 0) := by
      refine and_congr_right fun hwt ↦ ⟨fun heq s hst ↦
        hmin_lt s (by dsimp only [minT] at heq; rwa [heq]), fun hall ↦ ?_⟩
      have hw_min : M.evalNat1 w minT = 0 := hmin_iff.mpr ⟨t, le_rfl, hwt⟩
      exact le_antisymm hmin_le (not_lt.mp fun hlt ↦ hall minT hlt hw_min)
    simp only [rawF, compile_lam3, eval_app, eval_val, eval_here, eval_v1, eval_v2,
      app_opSub hC hA hQF, ht1, app_base_b w, app_base_b b,
      show M.app (M.app (opBddMin hC hA) w) (M.ofNat t) = M.ofNat minT from (M.ofNat_toNat _).symm,
      app_nat1 (fun a ↦ ofNat_toNat_eq _ _ (evalNat1_opMod2 hC hA hQF a)),
      app_opNot01_b, app_opLeInd_b, M.toNat_ofNat]
    set u1 := if M.evalNat1 w t = 0 then (1 : M.natCarrier) else 0
    set u2 := M.toNat (M.app (M.app (opEqInd hA) (M.ofNat minT)) (M.ofNat t))
    rw [show M.app (M.app (opEqInd hA) (M.ofNat minT)) (M.ofNat t) = M.ofNat u2 from
        (M.ofNat_toNat _).symm,
      ← M.ofNat_toNat (M.app (M.app (opAnd01 hC hA) (M.ofNat u1)) (M.ofNat u2))]
    simp only [app_opIte01_b, M.toNat_ofNat, ite_eq_left h1le]
    have hand_iff : M.toNat (M.app (M.app (opAnd01 hC hA) (M.ofNat u1)) (M.ofNat u2)) = 0 ↔
        ¬ (M.evalNat1 w t = 0 ∧ ∀ s < t, M.evalNat1 w s ≠ 0) := by
      rw [← not_iff_not, not_not, ← ne_eq,
        show (M.toNat (M.app (M.app (opAnd01 hC hA) (M.ofNat u1)) (M.ofNat u2)) ≠ 0) ↔
          M.toNat (M.app (M.app (opAnd01 hC hA) (M.ofNat u1)) (M.ofNat u2)) = 1 from
          ⟨eq_one_of_le_one_of_ne_zero (toNat_app_opAnd01_le hC hA u1 u2),
            fun h1 ↦ h1 ▸ one_ne_zero⟩,
        toNat_app_opAnd01_eq_one_iff, ← hleast_iff]
      have hu2_ne : u2 ≠ 0 ↔ u2 = 1 :=
        ⟨eq_one_of_le_one_of_ne_zero (eval_opEqInd_le hA _ _), fun h1 ↦ h1 ▸ one_ne_zero⟩
      have hu1_ne : u1 ≠ 0 ↔ M.evalNat1 w t = 0 := by
        change (if M.evalNat1 w t = 0 then (1 : M.natCarrier) else 0) ≠ 0 ↔ _
        split_ifs with hw <;> simp [hw]
      exact and_congr hu1_ne (hu2_ne.trans (eval_opEqInd_eq_one_iff hA minT t))
    by_cases hl : M.evalNat1 w t = 0 ∧ ∀ s < t, M.evalNat1 w s ≠ 0
    · rw [ite_eq_right one_ne_zero, ite_eq_right (mt hand_iff.mp (not_not.mpr hl)), ite_eq_left hl]
    · rw [ite_eq_right one_ne_zero, ite_eq_left (hand_iff.mpr hl), ite_eq_right hl]
  have hrawF_bin (w b : M.carrier (.base ⇒ .base)) (hb : M.IsBinSeq b) :
      M.IsBinSeq (M.app (M.app rawF w) b) := fun n ↦ by
    rcases eq_or_lt_of_le (zero_le : 0 ≤ n) with rfl | hpos
    · rw [hrawF_zero]; exact zero_le
    · obtain ⟨t, ht⟩ := exists_add_of_le (one_le_of_ne_zero (ne_of_gt hpos))
      rw [ht, add_comm 1 t, hrawF_succ]
      split_ifs <;> [exact hb 0; exact ExpArith.subM_le 1 _; exact hb _; exact ExpArith.subM_le 1 _]
  let gOp : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base) ⇒ (.base ⇒ .base)) :=
    (lam hC <| lam hC <| .app (.val (toCantorPoint hC hA))
      (.app (.app (.val rawF) v1) (.app (.val (fromCantorPoint hC hA)) .here))).compile
  have hg_app (w p : M.carrier (.base ⇒ .base)) : M.app (M.app gOp w) p =
      M.app (toCantorPoint hC hA) (M.app (M.app rawF w) (M.app (fromCantorPoint hC hA) p)) := by
    simp only [gOp, compile_lam2, eval_app, eval_val, eval_here, eval_v1]
  let h₂ : M.carrier (.base ⇒ .base) :=
    (lam hC <| .app (.app (.val (opAdd hA)) .here) (.val (M.ofNat 2))).compile
  have hh₂_ev (k : M.natCarrier) : M.evalNat1 h₂ k = k + 2 := by
    simp only [h₂, M.evalNat1_def, compile_lam, eval_app, eval_val, eval_here, app_opAdd,
      M.toNat_ofNat]
  have hg_map (w : M.carrier (.base ⇒ .base)) : X.MapsPoints X (M.app gOp w) :=
    (X.mapsPoints_iff X).mpr fun p _ ↦ by
      rw [hg_app]; exact isPoint_toCantorPoint hRCA _
  have hg_mod (w : M.carrier (.base ⇒ .base)) : X.IsModulusUniformCont X (M.app gOp w) h₂ :=
    (X.isModulusUniformCont_iff X).mpr fun k p q hp hq hpq ↦ by
    rw [hh₂_ev] at hpq
    set bp := M.app (fromCantorPoint hC hA) p; set bq := M.app (fromCantorPoint hC hA) q
    have hbp : M.IsBinSeq bp := isBinSeq_fromCantorPoint hC hA hQF hI0 p
    have hbq : M.IsBinSeq bq := isBinSeq_fromCantorPoint hC hA hQF hI0 q
    have htp := toCantorPoint_fromCantorPoint_pointEq hRCA hp
    have htq := toCantorPoint_fromCantorPoint_pointEq hRCA hq
    have hk12 : (k + 1) + 1 = k + 2 := by ring
    have hd_mid : X.DistLtPow2 (M.app (toCantorPoint hC hA) bp) q (k + 1) :=
      X.distLtPow2_triangle (isPoint_toCantorPoint hRCA bp) hp hq
        (hk12.symm ▸ (X.pointEq_iff).mp htp (k + 2)) (hk12.symm ▸ hpq)
    have hd_pq : X.DistLtPow2 (M.app (toCantorPoint hC hA) bp) (M.app (toCantorPoint hC hA) bq) k :=
      X.distLtPow2_triangle (isPoint_toCantorPoint hRCA bp) hq (isPoint_toCantorPoint hRCA bq)
        hd_mid (X.distLtPow2_symm (isPoint_toCantorPoint hRCA bq) hq
          ((X.pointEq_iff).mp htq (k + 1)))
    have hagree := (cantorCSMS_distLtPow2_toCantorPoint_iff hRCA hbp hbq k).mp hd_pq
    rw [hg_app, hg_app, cantorCSMS_distLtPow2_toCantorPoint_iff hRCA (hrawF_bin w bp hbp)
      (hrawF_bin w bq hbq) k]
    intro i hik
    rcases eq_or_lt_of_le (zero_le : 0 ≤ i) with rfl | hipos
    · rw [hrawF_zero, hrawF_zero]
    · obtain ⟨t, ht⟩ := exists_add_of_le (one_le_of_ne_zero (ne_of_gt hipos))
      have h0k : 0 < k := lt_of_lt_of_le hipos (le_of_lt hik)
      rw [ht, add_comm 1 t] at hik ⊢
      rw [hrawF_succ, hrawF_succ, hagree 0 h0k, hagree (t + 1) hik]
  let zeroPt : M.carrier (.base ⇒ .base) := cantorZeroPoint hC hA
  let onePt : M.carrier (.base ⇒ .base) := cantorOnePoint hC hA
  let Rmin : M.carrier ((.base ⇒ .base) ⇒ .base) :=
    (lam hC <| .app (.app (.val (fromCantorPoint hC hA))
      (.app (.app (.app (.val I) (.app (.val gOp) .here)) (.val h₂)) (.val zeroPt)))
      (.val (M.ofNat 0))).compile
  have hRmin_ev (w : M.carrier (.base ⇒ .base)) :
      M.evalApp2 Rmin w = M.evalNat1 (M.app (fromCantorPoint hC hA)
        (M.app (M.app (M.app I (M.app gOp w)) h₂) zeroPt)) 0 := by
    simp only [Rmin, M.evalApp2_def, M.evalNat1_def, compile_lam, eval_app, eval_val, eval_here]
  refine modelsExists2_of_modelsLLPO hRCA ((modelsLLPO_iff_modelsLLPOmin hRCA).mpr ⟨Rmin, ?_⟩)
  intro w n t _ hwt hmin
  rw [hRmin_ev]
  obtain ⟨q, r, hqr, hr2⟩ := ExpArith.exists_div_mod_of_isigma0 hI0 (a := t) ExpArith.two_pos
  have hmod_t : ExpArith.modM t 2 = r := (ExpArith.divM_eq_and_modM_eq hqr hr2).2
  let zSeq := M.app (combK hC .base .base) (M.ofNat 0)
  let oSeq := M.app (combK hC .base .base) (M.ofNat 1)
  have hzSeq_bin : M.IsBinSeq zSeq := fun _ ↦ by
    simp only [zSeq, M.evalNat1_def, app_combK, M.toNat_ofNat]; exact zero_le
  have hoSeq_bin : M.IsBinSeq oSeq := fun _ ↦ by
    simp only [oSeq, M.evalNat1_def, app_combK, M.toNat_ofNat]; exact le_rfl
  have hpre : ∃ p₀, X.IsPoint p₀ ∧ X.PointEq (M.app (M.app gOp w) p₀) zeroPt := by
    rcases ExpArith.eq_zero_or_one_of_lt_two hr2 with rfl | rfl
    · refine ⟨zeroPt, isPoint_cantorZeroPoint hRCA, ?_⟩
      have hbf : M.app (fromCantorPoint hC hA) zeroPt = zSeq := by
        dsimp only [zeroPt, zSeq]
        rw [cantorZeroPoint_def, cantorConstPoint_def]
        exact fromCantorPoint_toCantorPoint hRCA hzSeq_bin
      have hraw_eq : M.app (M.app rawF w) zSeq = zSeq := M.ext_evalNat1 fun i ↦ by
        have hz_ev (k : M.natCarrier) : M.evalNat1 zSeq k = 0 := by
          simp only [zSeq, M.evalNat1_def, app_combK, M.toNat_ofNat]
        rw [hz_ev]
        rcases eq_or_lt_of_le (zero_le : 0 ≤ i) with rfl | hipos
        · exact hrawF_zero w zSeq
        · obtain ⟨u, hu⟩ := exists_add_of_le (one_le_of_ne_zero (ne_of_gt hipos))
          rw [hu, add_comm 1 u, hrawF_succ, hz_ev, hz_ev, ite_eq_left rfl]
          split_ifs with hlu hmu
          · rfl
          · have hut : u = t := le_antisymm (not_lt.mp fun htu ↦ hlu.2 t htu hwt)
              (not_lt.mp fun hut ↦ hmin u hut hlu.1)
            exact absurd (hut ▸ hmod_t) hmu
          · rfl
      dsimp only [zeroPt]
      rw [hg_app, hbf, hraw_eq, cantorZeroPoint_def, cantorConstPoint_def]
      exact X.pointEq_refl (isPoint_toCantorPoint hRCA zSeq)
    · refine ⟨onePt, isPoint_cantorOnePoint hRCA, ?_⟩
      have hbf : M.app (fromCantorPoint hC hA) onePt = oSeq := by
        dsimp only [onePt, oSeq]
        rw [cantorOnePoint_def, cantorConstPoint_def]
        exact fromCantorPoint_toCantorPoint hRCA hoSeq_bin
      have hraw_eq : M.app (M.app rawF w) oSeq = zSeq := M.ext_evalNat1 fun i ↦ by
        have hz_ev (k : M.natCarrier) : M.evalNat1 zSeq k = 0 := by
          simp only [zSeq, M.evalNat1_def, app_combK, M.toNat_ofNat]
        have ho_ev (k : M.natCarrier) : M.evalNat1 oSeq k = 1 := by
          simp only [oSeq, M.evalNat1_def, app_combK, M.toNat_ofNat]
        rw [hz_ev]
        rcases eq_or_lt_of_le (zero_le : 0 ≤ i) with rfl | hipos
        · exact hrawF_zero w oSeq
        · obtain ⟨u, hu⟩ := exists_add_of_le (one_le_of_ne_zero (ne_of_gt hipos))
          rw [hu, add_comm 1 u, hrawF_succ, ho_ev, ho_ev, subM_self]
          split_ifs with hlu hmu h10
          · have hut : u = t := le_antisymm (not_lt.mp fun htu ↦ hlu.2 t htu hwt)
              (not_lt.mp fun hut ↦ hmin u hut hlu.1)
            exact absurd (hmu.symm.trans (hut ▸ hmod_t)) zero_ne_one
          · rfl
          · exact absurd h10 one_ne_zero
          · rfl
      dsimp only [zeroPt]
      rw [hg_app, hbf, hraw_eq, cantorZeroPoint_def, cantorConstPoint_def]
      exact X.pointEq_refl (isPoint_toCantorPoint hRCA zSeq)
  have hsel_eq := (hI (M.app gOp w) h₂ (hg_map w) (hg_mod w)).2 zeroPt
    (isPoint_cantorZeroPoint hRCA) hpre
  set pSel := M.app (M.app (M.app I (M.app gOp w)) h₂) zeroPt
  set bSel := M.app (fromCantorPoint hC hA) pSel
  have hbSel : M.IsBinSeq bSel := isBinSeq_fromCantorPoint hC hA hQF hI0 pSel
  dsimp only [zeroPt] at hsel_eq
  rw [hg_app, cantorZeroPoint_def, cantorConstPoint_def,
    cantorCSMS_pointEq_toCantorPoint_iff hRCA (hrawF_bin w bSel hbSel) hzSeq_bin] at hsel_eq
  have ht1_zero : M.evalNat1 (M.app (M.app rawF w) bSel) (t + 1) = 0 := by
    rw [hsel_eq]; simp only [zSeq, M.evalNat1_def, app_combK, M.toNat_ofNat]
  rw [hrawF_succ, ite_eq_left ⟨hwt, hmin⟩, hmod_t] at ht1_zero
  rcases ExpArith.eq_zero_or_one_of_lt_two hr2 with rfl | rfl
  · rw [ite_eq_left rfl] at ht1_zero
    rw [ht1_zero, hmod_t, (ExpArith.divM_eq_and_modM_eq (q := 0) (r := 0) (by ring)
      ExpArith.two_pos).2]
  · rw [ite_eq_right one_ne_zero] at ht1_zero
    have hb1 : M.evalNat1 bSel 0 = 1 := by
      rcases eq_or_lt_of_le (zero_le : 0 ≤ M.evalNat1 bSel 0) with h0 | hpos
      · rw [← h0, subM_zero] at ht1_zero; exact absurd ht1_zero one_ne_zero
      · exact le_antisymm (hbSel 0) (one_le_of_ne_zero (ne_of_gt hpos))
    have h12 : (1 : M.natCarrier) < 2 := by
      rw [← one_add_one_eq_two]; exact ExpArith.lt_add_one 1
    rw [hb1, hmod_t, (ExpArith.divM_eq_and_modM_eq (q := 0) (r := 1) (by ring) h12).2]

/-- **Lemma 6.5**: over $\mathsf{RCA}_0^\omega$, the following are
equivalent:
1. Kleene's $(\exists^2)$;
2. every compact coded complete separable metric space $X$ admits a pre-image selector;
3. Cantor space $2^{\mathbb{N}}$ admits a pre-image selector. -/
theorem modelsExists2_tfae_preimageSelector {M : TypeStructure} (hRCA : M.IsRCA0Omega) :
    List.TFAE [M.ModelsExists2,
      ∀ X : CodedCSMS M, X.IsCompact → ∃ I, IsPreimageSelector X I,
      ∃ I, IsPreimageSelector (cantorCSMS hRCA) I] := by
  tfae_have 1 → 2 := fun hEx X hCmp ↦ exists_preimageSelector_of_modelsExists2 hRCA hEx hCmp
  tfae_have 2 → 3 := fun hall ↦ hall (cantorCSMS hRCA) (isCompact_cantorCSMS hRCA)
  tfae_have 3 → 1 := fun ⟨I, hI⟩ ↦ modelsExists2_of_cantor_preimageSelector hRCA hI
  tfae_finish

end Papers.arxiv_2303_05355
