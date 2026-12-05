module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bishal Deb, Alan D. Sokal, "A Remark on
   Continued Fractions for Permutations and D-Permutations with a Weight -1 per Cycle",
   arXiv:2306.11500, https://arxiv.org/abs/2306.11500, DOI: https://doi.org/10.37236/12149.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LatticePath.ContinuedFraction
public import Papers.arxiv_2306_11500.CycleParity
public import Papers.arxiv_2306_11500.MotzkinHistoryBijection

/-!
# Master Polynomials and `λ = 1` Continued Fractions for `arXiv:2306.11500`

This module defines the master multivariate polynomials for permutations (`permMasterPoly`) and
D-permutations (`dpermMasterPoly`), and proves unconditionally at `λ = 1` using the Motzkin-history
bijection (`MotzkinHistoryBijection`):

1. `permMasterJFraction_one`: the Sokal–Zeng first master J-fraction for permutations
   (`Sokal--Zeng 2022, Theorem 2.9`; `\label{eq.thm.permutations.Jtype.final1}`).
2. `dpermMasterTFraction_one`: the Deb–Sokal first master T-fraction for D-permutations
   (`Deb--Sokal 2022, Theorem 3.11`; `\label{eq.thm.Tfrac.first.master}`).
-/

@[expose] public section

namespace Papers.arxiv_2306_11500

open PaperLib
open PaperLib.Combinatorics
open Combinatorics
open Equiv
open Equiv.Perm
open scoped PowerSeries

/-! ### Master polynomials for permutations and D-permutations -/

section MasterPolynomials

/-- Master multivariate polynomial `P_n(a, b, c, d, e, λ)` enumerating `Perm (Fin n)` by the
5-way cycle classification, index-refined crossings and nestings, fixed-point pseudo-nestings,
and total cycle count. -/
def permMasterPoly {A : Type*} [CommRing A]
    (a b c d : ℕ → ℕ → A) (e : ℕ → A) (lam : A) (n : ℕ) : A :=
  ∑ σ : Perm (Fin n),
    lam ^ σ.totalCycleCount *
      (∏ i ∈ σ.cycleValleySet, a (σ.upperCrossingsAt i) (σ.upperNestingsAt i)) *
      (∏ i ∈ σ.cyclePeakSet, b (σ.lowerCrossingsAt i) (σ.lowerNestingsAt i)) *
      (∏ i ∈ σ.cycleDoubleFallSet, c (σ.lowerCrossingsAt i) (σ.lowerNestingsAt i)) *
      (∏ i ∈ σ.cycleDoubleRiseSet, d (σ.upperCrossingsAt i) (σ.upperNestingsAt i)) *
      (∏ i ∈ σ.fixedPointFinset, e (σ.pseudoNestingsAt i))

theorem permMasterPoly_def {A : Type*} [CommRing A]
    (a b c d : ℕ → ℕ → A) (e : ℕ → A) (lam : A) (n : ℕ) :
    permMasterPoly a b c d e lam n =
      ∑ σ : Perm (Fin n),
        lam ^ σ.totalCycleCount *
          (∏ i ∈ σ.cycleValleySet, a (σ.upperCrossingsAt i) (σ.upperNestingsAt i)) *
          (∏ i ∈ σ.cyclePeakSet, b (σ.lowerCrossingsAt i) (σ.lowerNestingsAt i)) *
          (∏ i ∈ σ.cycleDoubleFallSet, c (σ.lowerCrossingsAt i) (σ.lowerNestingsAt i)) *
          (∏ i ∈ σ.cycleDoubleRiseSet, d (σ.upperCrossingsAt i) (σ.upperNestingsAt i)) *
          (∏ i ∈ σ.fixedPointFinset, e (σ.pseudoNestingsAt i)) := rfl

@[simp] theorem permMasterPoly_zero {A : Type*} [CommRing A]
    (a b c d : ℕ → ℕ → A) (e : ℕ → A) (lam : A) :
    permMasterPoly a b c d e lam 0 = 1 := by
  have hemp : ∀ s : Finset (Fin 0), s = ∅ := fun s ↦
    Finset.eq_empty_of_forall_notMem fun i _ ↦ absurd i.isLt (by omega)
  rw [permMasterPoly, Fintype.sum_eq_single (1 : Perm (Fin 0))
    (fun σ h ↦ False.elim (h (Subsingleton.elim σ 1)))]
  simp [totalCycleCount_one, hemp]

/-- Master multivariate polynomial `Q_n(a, b, c, d, e, f, λ)` enumerating D-permutations
`dpermFinset n` on `Fin (2 * n)` by the 5-way cycle classification, index-refined crossings
and nestings, parity-refined fixed-point pseudo-nestings (`evenfixSet`, `oddfixSet`), and
total cycle count. -/
def dpermMasterPoly {A : Type*} [CommRing A]
    (a b c d : ℕ → ℕ → A) (e f : ℕ → A) (lam : A) (n : ℕ) : A :=
  ∑ σ ∈ dpermFinset n,
    lam ^ σ.totalCycleCount *
      (∏ i ∈ σ.cycleValleySet, a (σ.upperCrossingsAt i) (σ.upperNestingsAt i)) *
      (∏ i ∈ σ.cyclePeakSet, b (σ.lowerCrossingsAt i) (σ.lowerNestingsAt i)) *
      (∏ i ∈ σ.cycleDoubleFallSet, c (σ.lowerCrossingsAt i) (σ.lowerNestingsAt i)) *
      (∏ i ∈ σ.cycleDoubleRiseSet, d (σ.upperCrossingsAt i) (σ.upperNestingsAt i)) *
      (∏ i ∈ evenfixSet σ, e (σ.pseudoNestingsAt i)) *
      (∏ i ∈ oddfixSet σ, f (σ.pseudoNestingsAt i))

theorem dpermMasterPoly_def {A : Type*} [CommRing A]
    (a b c d : ℕ → ℕ → A) (e f : ℕ → A) (lam : A) (n : ℕ) :
    dpermMasterPoly a b c d e f lam n =
      ∑ σ ∈ dpermFinset n,
        lam ^ σ.totalCycleCount *
          (∏ i ∈ σ.cycleValleySet, a (σ.upperCrossingsAt i) (σ.upperNestingsAt i)) *
          (∏ i ∈ σ.cyclePeakSet, b (σ.lowerCrossingsAt i) (σ.lowerNestingsAt i)) *
          (∏ i ∈ σ.cycleDoubleFallSet, c (σ.lowerCrossingsAt i) (σ.lowerNestingsAt i)) *
          (∏ i ∈ σ.cycleDoubleRiseSet, d (σ.upperCrossingsAt i) (σ.upperNestingsAt i)) *
          (∏ i ∈ evenfixSet σ, e (σ.pseudoNestingsAt i)) *
          (∏ i ∈ oddfixSet σ, f (σ.pseudoNestingsAt i)) := rfl

@[simp] theorem dpermMasterPoly_zero {A : Type*} [CommRing A]
    (a b c d : ℕ → ℕ → A) (e f : ℕ → A) (lam : A) :
    dpermMasterPoly a b c d e f lam 0 = 1 := by
  have hd : dpermFinset 0 = {1} := by
    ext σ
    simp only [mem_dpermFinset_iff, Finset.mem_singleton]
    refine ⟨fun _ ↦ ?_, fun h ↦ ?_⟩
    · ext i; exact absurd i.isLt (by omega)
    · subst h; intro i; exact absurd i.isLt (by omega)
  have hemp : ∀ s : Finset (Fin (2 * 0)), s = ∅ := fun s ↦
    Finset.eq_empty_of_forall_notMem fun i _ ↦ absurd i.isLt (by omega)
  rw [dpermMasterPoly, hd, Finset.sum_singleton]
  simp [totalCycleCount_one, hemp]

end MasterPolynomials

/-! ### Sokal–Zeng `λ = 1` Master J-Fraction (Theorem 2.9) -/

section PermMasterJFractionOne

private lemma sum_label_up_weight {A : Type*} [CommRing A]
    (a b c d : ℕ → ℕ → A) (e : ℕ → A) (h : ℕ) :
    ∑ lbl : MotzkinStepLabel .up h, lbl.weight a b c d e =
      ∑ ℓ ∈ Finset.range (h + 1), a ℓ (h - ℓ) := by
  let eqv : MotzkinStepLabel .up h ≃ Fin (h + 1) :=
    ⟨fun | .up _ ℓ => ℓ, fun ℓ ↦ .up h ℓ, fun | .up _ _ => rfl, fun _ ↦ rfl⟩
  rw [Fintype.sum_equiv eqv _ (fun ℓ ↦ a ℓ.1 (h - ℓ.1)) (fun | .up _ _ => rfl),
    Fin.sum_univ_eq_sum_range (fun ℓ ↦ a ℓ (h - ℓ)) (h + 1)]

private lemma sum_label_down_weight {A : Type*} [CommRing A]
    (a b c d : ℕ → ℕ → A) (e : ℕ → A) (h' : ℕ) :
    ∑ lbl : MotzkinStepLabel .down (h' + 1), lbl.weight a b c d e =
      ∑ ℓ ∈ Finset.range (h' + 1), b ℓ (h' - ℓ) := by
  let eqv : MotzkinStepLabel .down (h' + 1) ≃ Fin (h' + 1) :=
    ⟨fun | .down _ ℓ => ℓ, fun ℓ ↦ .down (h' + 1) ℓ, fun | .down _ _ => rfl, fun _ ↦ rfl⟩
  rw [Fintype.sum_equiv eqv _ (fun ℓ ↦ b ℓ.1 (h' - ℓ.1)) (fun | .down _ _ => rfl),
    Fin.sum_univ_eq_sum_range (fun ℓ ↦ b ℓ (h' - ℓ)) (h' + 1)]

private lemma sum_label_level_weight {A : Type*} [CommRing A]
    (a b c d : ℕ → ℕ → A) (e : ℕ → A) (h : ℕ) :
    ∑ lbl : MotzkinStepLabel .level h, lbl.weight a b c d e =
      (∑ ℓ ∈ Finset.range h, c ℓ (h - 1 - ℓ)) +
        (∑ ℓ ∈ Finset.range h, d ℓ (h - 1 - ℓ)) + e h := by
  rw [Fintype.sum_equiv (MotzkinStepLabel.levelEquiv h) _ (fun x ↦ match x with
      | Sum.inl () => e h
      | Sum.inr (Sum.inl ℓ) => d ℓ.1 (h - 1 - ℓ.1)
      | Sum.inr (Sum.inr ℓ) => c ℓ.1 (h - 1 - ℓ.1))
    (fun lbl ↦ by cases lbl <;> rfl)]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique,
    Fin.sum_univ_eq_sum_range (fun ℓ ↦ d ℓ (h - 1 - ℓ)) h,
    Fin.sum_univ_eq_sum_range (fun ℓ ↦ c ℓ (h - 1 - ℓ)) h]
  ring

private lemma prod_range_mul_sum_histWeight {A : Type*} [CommRing A]
    (a b c d : ℕ → ℕ → A) (e : ℕ → A) :
    ∀ (p j l : ℕ),
      (∏ i ∈ Finset.range j, ∑ ℓ ∈ Finset.range (i + 1), a ℓ (i - ℓ)) *
          (∑ ω : MotzkinHistoryPath p j l, ω.weight a b c d e) =
        (∏ i ∈ Finset.range l, ∑ ℓ ∈ Finset.range (i + 1), a ℓ (i - ℓ)) *
          motzkinWeightSum
            (fun h ↦ (∑ ℓ ∈ Finset.range h, c ℓ (h - 1 - ℓ)) +
              (∑ ℓ ∈ Finset.range h, d ℓ (h - 1 - ℓ)) + e h)
            (fun y ↦ match y with
              | 0 => 0
              | y' + 1 =>
                (∑ ℓ ∈ Finset.range (y' + 1), a ℓ (y' - ℓ)) *
                  (∑ ℓ ∈ Finset.range (y' + 1), b ℓ (y' - ℓ)))
            p j l
  | 0, j, l => by
    rw [motzkinWeightSum_zero]
    by_cases hjl : j = l
    · subst hjl
      rw [Fintype.sum_eq_single (MotzkinHistoryPath.nil j)
        (fun ω hne ↦ by cases ω; exact False.elim (hne rfl))]
      simp
    · have hempty : IsEmpty (MotzkinHistoryPath 0 j l) := ⟨fun ω ↦ by cases ω; exact hjl rfl⟩
      simp [hjl]
  | p + 1, j, l => by
    let upS := fun i : ℕ ↦ ∑ ℓ ∈ Finset.range (i + 1), a ℓ (i - ℓ)
    let dnS := fun i : ℕ ↦ ∑ ℓ ∈ Finset.range (i + 1), b ℓ (i - ℓ)
    let γ : ℕ → A := fun h ↦
      (∑ ℓ ∈ Finset.range h, c ℓ (h - 1 - ℓ)) +
        (∑ ℓ ∈ Finset.range h, d ℓ (h - 1 - ℓ)) + e h
    let lam : ℕ → A := fun y ↦ match y with | 0 => 0 | y' + 1 => upS y' * dnS y'
    have hs_split :
        (∑ ω : MotzkinHistoryPath (p + 1) j l, ω.weight a b c d e) =
          upS j * (∑ tail : MotzkinHistoryPath p (j + 1) l, tail.weight a b c d e) +
            γ j * (∑ tail : MotzkinHistoryPath p j l, tail.weight a b c d e) +
            (match j with
              | 0 => 0
              | j' + 1 =>
                dnS j' * (∑ tail : MotzkinHistoryPath p j' l, tail.weight a b c d e)) := by
      cases j with
      | zero =>
        let _ : Fintype
            ((Σ _ : MotzkinStepLabel .up 0, MotzkinHistoryPath p (0 + 1) l) ⊕
              (Σ _ : MotzkinStepLabel .level 0, MotzkinHistoryPath p 0 l) ⊕ Empty) :=
          inferInstance
        let eqv := (MotzkinHistoryPath.equivSuccLeft p 0 l).symm
        rw [← Fintype.sum_equiv eqv _ (fun ω ↦ ω.weight a b c d e) (fun _ ↦ rfl)]
        simp only [Fintype.sum_sum_type, Fintype.sum_empty, add_zero, Fintype.sum_sigma]
        have h1 : ∀ (x : MotzkinStepLabel .up 0) (y : MotzkinHistoryPath p (0 + 1) l),
            (eqv (Sum.inl ⟨x, y⟩)).weight a b c d e =
              x.weight a b c d e * y.weight a b c d e := fun _ _ ↦ rfl
        have h2 : ∀ (x : MotzkinStepLabel .level 0) (y : MotzkinHistoryPath p 0 l),
            (eqv (Sum.inr (Sum.inl ⟨x, y⟩))).weight a b c d e =
              x.weight a b c d e * y.weight a b c d e := fun _ _ ↦ rfl
        simp_rw [h1, h2, ← Finset.mul_sum, ← Finset.sum_mul,
          sum_label_up_weight, sum_label_level_weight]
        simp [upS, γ]
      | succ j' =>
        let _ : Fintype
            ((Σ _ : MotzkinStepLabel .up (j' + 1), MotzkinHistoryPath p (j' + 1 + 1) l) ⊕
              (Σ _ : MotzkinStepLabel .level (j' + 1), MotzkinHistoryPath p (j' + 1) l) ⊕
              (Σ _ : MotzkinStepLabel .down (j' + 1), MotzkinHistoryPath p j' l)) :=
          inferInstance
        let eqv := (MotzkinHistoryPath.equivSuccLeft p (j' + 1) l).symm
        rw [← Fintype.sum_equiv eqv _ (fun ω ↦ ω.weight a b c d e) (fun _ ↦ rfl)]
        simp only [Fintype.sum_sum_type, Fintype.sum_sigma]
        have h1 : ∀ (x : MotzkinStepLabel .up (j' + 1))
            (y : MotzkinHistoryPath p (j' + 1 + 1) l),
            (eqv (Sum.inl ⟨x, y⟩)).weight a b c d e =
              x.weight a b c d e * y.weight a b c d e := fun _ _ ↦ rfl
        have h2 : ∀ (x : MotzkinStepLabel .level (j' + 1))
            (y : MotzkinHistoryPath p (j' + 1) l),
            (eqv (Sum.inr (Sum.inl ⟨x, y⟩))).weight a b c d e =
              x.weight a b c d e * y.weight a b c d e := fun _ _ ↦ rfl
        have h3 : ∀ (x : MotzkinStepLabel .down (j' + 1))
            (y : MotzkinHistoryPath p j' l),
            (eqv (Sum.inr (Sum.inr ⟨x, y⟩))).weight a b c d e =
              x.weight a b c d e * y.weight a b c d e := fun _ _ ↦ rfl
        simp_rw [h1, h2, h3, ← Finset.mul_sum, ← Finset.sum_mul,
          sum_label_up_weight, sum_label_level_weight, sum_label_down_weight]
        dsimp only [upS, dnS, γ]
        ring
    change (∏ i ∈ Finset.range j, upS i) * _ =
      (∏ i ∈ Finset.range l, upS i) * motzkinWeightSum γ lam (p + 1) j l
    rw [hs_split, motzkinWeightSum_succ_left]
    have ih_up := prod_range_mul_sum_histWeight a b c d e p (j + 1) l
    have ih_lv := prod_range_mul_sum_histWeight a b c d e p j l
    cases j with
    | zero =>
      have hup_prod : (∏ i ∈ Finset.range 0, upS i) * upS 0 = ∏ i ∈ Finset.range 1, upS i := by
        simp
      change (∏ i ∈ Finset.range 0, upS i) * _ = _
      rw [mul_add, mul_add, mul_zero, add_zero, ← mul_assoc, hup_prod, ih_up,
        mul_left_comm (∏ i ∈ Finset.range 0, upS i) (γ 0), ih_lv]
      ring
    | succ j' =>
      have ih_dn := prod_range_mul_sum_histWeight a b c d e p j' l
      have hup_prod :
          (∏ i ∈ Finset.range (j' + 1), upS i) * upS (j' + 1) =
            ∏ i ∈ Finset.range (j' + 2), upS i := by
        rw [show j' + 2 = (j' + 1) + 1 by rfl, Finset.prod_range_succ (n := j' + 1)]
      have hdn_prod :
          (∏ i ∈ Finset.range (j' + 1), upS i) * dnS j' =
            lam (j' + 1) * (∏ i ∈ Finset.range j', upS i) := by
        rw [Finset.prod_range_succ (n := j')]
        change _ = (upS j' * dnS j') * _
        ring
      change (∏ i ∈ Finset.range (j' + 1), upS i) * _ = _
      dsimp only
      rw [mul_add, mul_add, ← mul_assoc (∏ i ∈ Finset.range (j' + 1), upS i) (upS (j' + 1)),
        hup_prod, ih_up, mul_left_comm (∏ i ∈ Finset.range (j' + 1), upS i) (γ (j' + 1)), ih_lv,
        ← mul_assoc (∏ i ∈ Finset.range (j' + 1), upS i) (dnS j'), hdn_prod,
        mul_assoc (lam (j' + 1)), ih_dn]
      change (∏ i ∈ Finset.range l, upS i) * _ +
          γ (j' + 1) * ((∏ i ∈ Finset.range l, upS i) * _) +
          lam (j' + 1) * ((∏ i ∈ Finset.range l, upS i) * _) =
        (∏ i ∈ Finset.range l, upS i) *
          (motzkinWeightSum γ lam p (j' + 2) l +
            γ (j' + 1) * motzkinWeightSum γ lam p (j' + 1) l +
            lam (j' + 1) * motzkinWeightSum γ lam p j' l)
      ring

/-- **Sokal–Zeng first master J-fraction (`\cite[Theorem~2.9]{Sokal-Zeng_masterpoly}`)**:
ordinary generating series for `permMasterPoly a b c d e 1` as a formal J-fraction in `A⟦X⟧`. -/
theorem permMasterJFraction_one {A : Type*} [CommRing A]
    (a b c d : ℕ → ℕ → A) (e : ℕ → A) :
    PowerSeries.mk (fun n ↦ permMasterPoly a b c d e 1 n) =
      PowerSeries.jFraction
        (fun n ↦ (∑ ℓ ∈ Finset.range n, c ℓ (n - 1 - ℓ)) +
          (∑ ℓ ∈ Finset.range n, d ℓ (n - 1 - ℓ)) + e n)
        (fun k ↦ (∑ ℓ ∈ Finset.range (k + 1), a ℓ (k - ℓ)) *
          (∑ ℓ ∈ Finset.range (k + 1), b ℓ (k - ℓ))) := by
  let γ : ℕ → A := fun n ↦
    (∑ ℓ ∈ Finset.range n, c ℓ (n - 1 - ℓ)) +
      (∑ ℓ ∈ Finset.range n, d ℓ (n - 1 - ℓ)) + e n
  let β : ℕ → A := fun k ↦
    (∑ ℓ ∈ Finset.range (k + 1), a ℓ (k - ℓ)) *
      (∑ ℓ ∈ Finset.range (k + 1), b ℓ (k - ℓ))
  rw [← motzkinGeneratingSeries_eq_jFraction γ β]
  ext n
  rw [PowerSeries.coeff_mk, coeff_motzkinGeneratingSeries]
  have hsum :
      ∑ ω : MotzkinHistoryPath n 0 0, ω.weight a b c d e =
        motzkinWeightSum γ (fun y ↦ match y with | 0 => 0 | y' + 1 => β y') n 0 0 := by
    have h0 := prod_range_mul_sum_histWeight a b c d e n 0 0
    simp only [Finset.range_zero, Finset.prod_empty, one_mul] at h0
    exact h0
  refine Eq.trans ?_ hsum
  rw [permMasterPoly]
  exact (Fintype.sum_equiv (permEquivMotzkinHistory n)
    (fun σ ↦ (1 : A) ^ σ.totalCycleCount *
      (∏ i ∈ σ.cycleValleySet, a (σ.upperCrossingsAt i) (σ.upperNestingsAt i)) *
      (∏ i ∈ σ.cyclePeakSet, b (σ.lowerCrossingsAt i) (σ.lowerNestingsAt i)) *
      (∏ i ∈ σ.cycleDoubleFallSet, c (σ.lowerCrossingsAt i) (σ.lowerNestingsAt i)) *
      (∏ i ∈ σ.cycleDoubleRiseSet, d (σ.upperCrossingsAt i) (σ.upperNestingsAt i)) *
      (∏ i ∈ σ.fixedPointFinset, e (σ.pseudoNestingsAt i)))
    (fun ω ↦ ω.weight a b c d e)
    (fun σ ↦ by simp [one_pow, weight_historyOfPerm]))

end PermMasterJFractionOne

/-! ### Deb–Sokal `λ = 1` Master T-Fraction for D-Permutations (Theorem 3.11) -/

section DPermMasterTFractionOne

private def stepDPermWeight {A : Type*} [Zero A]
    (a b c d : ℕ → ℕ → A) (e f : ℕ → A) (isEven : Bool) :
    ∀ {s : MotzkinStep} {h : ℕ}, MotzkinStepLabel s h → A
  | .up, h, .up _ ℓ => if isEven = true then a ℓ.1 (h - ℓ.1) else 0
  | .down, h, .down _ ℓ => if isEven = false then b ℓ.1 (h - 1 - ℓ.1) else 0
  | .level, h, .levelFix _ => if isEven then f h else e h
  | .level, h, .levelCdrise _ ℓ => if isEven = true then d ℓ.1 (h - 1 - ℓ.1) else 0
  | .level, h, .levelCdfall _ ℓ => if isEven = false then c ℓ.1 (h - 1 - ℓ.1) else 0

private def pathDPermWeight {A : Type*} [Mul A] [One A] [Zero A]
    (a b c d : ℕ → ℕ → A) (e f : ℕ → A) (isEven : Bool) {p j l : ℕ} :
    MotzkinHistoryPath p j l → A
  | .nil _ => 1
  | .cons _ _ lbl tail =>
      stepDPermWeight a b c d e f isEven lbl * pathDPermWeight a b c d e f (!isEven) tail

private def pathDPermPosWeight {A : Type*} [Mul A] [One A] [Zero A]
    (a b c d : ℕ → ℕ → A) (e f : ℕ → A) (isEven : Bool) {p j l : ℕ} :
    MotzkinHistoryPath p j l → A
  | .nil j => if 0 < j then 1 else 0
  | .cons (j := j) _ _ lbl tail =>
      if 0 < j then
        stepDPermWeight a b c d e f isEven lbl * pathDPermPosWeight a b c d e f (!isEven) tail
      else 0

private lemma pathDPermWeight_eq_ite {A : Type*} [CommRing A]
    (a b c d : ℕ → ℕ → A) (e f : ℕ → A) :
    ∀ {p j l : ℕ} (isEven : Bool) (ω : MotzkinHistoryPath p j l),
      pathDPermWeight a b c d e f isEven ω =
        if ω.IsDPerm isEven then ω.dpermWeight a b c d e f isEven else 0
  | 0, _, _, isEven, .nil _ => by
    simp [pathDPermWeight]
  | p + 1, j, l, isEven, .cons s hs lbl tail => by
    simp only [pathDPermWeight, MotzkinHistoryPath.dpermWeight_cons,
      MotzkinHistoryPath.isDPerm_cons, pathDPermWeight_eq_ite a b c d e f (!isEven) tail]
    cases lbl with
    | up _ _ => cases isEven <;> simp [stepDPermWeight]
    | down _ _ => cases isEven <;> simp [stepDPermWeight]
    | levelFix _ =>
      cases isEven <;> simp only [stepDPermWeight, MotzkinStepLabel.dpermWeight_levelFix,
        MotzkinStepLabel.isDPermStep_levelFix, true_and] <;> split_ifs <;> simp
    | levelCdrise _ _ => cases isEven <;> simp [stepDPermWeight]
    | levelCdfall _ _ => cases isEven <;> simp [stepDPermWeight]

private lemma sum_stepDPermWeight_up {A : Type*} [CommRing A]
    (a b c d : ℕ → ℕ → A) (e f : ℕ → A) (isEven : Bool) (h : ℕ) :
    ∑ lbl : MotzkinStepLabel .up h, stepDPermWeight a b c d e f isEven lbl =
      if isEven = true then ∑ ℓ ∈ Finset.range (h + 1), a ℓ (h - ℓ) else 0 := by
  let eqv : MotzkinStepLabel .up h ≃ Fin (h + 1) :=
    ⟨fun | .up _ ℓ => ℓ, fun ℓ ↦ .up h ℓ, fun | .up _ _ => rfl, fun _ ↦ rfl⟩
  rw [Fintype.sum_equiv eqv _ (fun ℓ ↦ if isEven = true then a ℓ.1 (h - ℓ.1) else 0)
    (fun | .up _ _ => rfl)]
  cases isEven with
  | false => simp
  | true => simp [Fin.sum_univ_eq_sum_range (fun ℓ ↦ a ℓ (h - ℓ)) (h + 1)]

private lemma sum_stepDPermWeight_down {A : Type*} [CommRing A]
    (a b c d : ℕ → ℕ → A) (e f : ℕ → A) (isEven : Bool) (h' : ℕ) :
    ∑ lbl : MotzkinStepLabel .down (h' + 1), stepDPermWeight a b c d e f isEven lbl =
      if isEven = false then ∑ ℓ ∈ Finset.range (h' + 1), b ℓ (h' - ℓ) else 0 := by
  let eqv : MotzkinStepLabel .down (h' + 1) ≃ Fin (h' + 1) :=
    ⟨fun | .down _ ℓ => ℓ, fun ℓ ↦ .down (h' + 1) ℓ, fun | .down _ _ => rfl, fun _ ↦ rfl⟩
  rw [Fintype.sum_equiv eqv _ (fun ℓ ↦ if isEven = false then b ℓ.1 (h' - ℓ.1) else 0)
    (fun | .down _ _ => rfl)]
  cases isEven with
  | false => simp [Fin.sum_univ_eq_sum_range (fun ℓ ↦ b ℓ (h' - ℓ)) (h' + 1)]
  | true => simp

private lemma sum_stepDPermWeight_level {A : Type*} [CommRing A]
    (a b c d : ℕ → ℕ → A) (e f : ℕ → A) (isEven : Bool) (h : ℕ) :
    ∑ lbl : MotzkinStepLabel .level h, stepDPermWeight a b c d e f isEven lbl =
      if isEven = true then f h + ∑ ℓ ∈ Finset.range h, d ℓ (h - 1 - ℓ)
      else e h + ∑ ℓ ∈ Finset.range h, c ℓ (h - 1 - ℓ) := by
  rw [Fintype.sum_equiv (MotzkinStepLabel.levelEquiv h) _ (fun x ↦ match x with
      | Sum.inl () => if isEven then f h else e h
      | Sum.inr (Sum.inl ℓ) => if isEven = true then d ℓ.1 (h - 1 - ℓ.1) else 0
      | Sum.inr (Sum.inr ℓ) => if isEven = false then c ℓ.1 (h - 1 - ℓ.1) else 0)
    (fun lbl ↦ by cases lbl <;> rfl)]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique]
  cases isEven with
  | false => simp [Fin.sum_univ_eq_sum_range (fun ℓ ↦ c ℓ (h - 1 - ℓ)) h]
  | true => simp [Fin.sum_univ_eq_sum_range (fun ℓ ↦ d ℓ (h - 1 - ℓ)) h]

private def dpermStepRec {A : Type*} [CommRing A]
    (a b c d : ℕ → ℕ → A) (e f : ℕ → A) (isEven : Bool) (p j l : ℕ) : A :=
  ∑ ω : MotzkinHistoryPath p j l, pathDPermWeight a b c d e f isEven ω

private def dpermPosRec {A : Type*} [CommRing A]
    (a b c d : ℕ → ℕ → A) (e f : ℕ → A) (isEven : Bool) (p j l : ℕ) : A :=
  ∑ ω : MotzkinHistoryPath p j l, pathDPermPosWeight a b c d e f isEven ω

private lemma dpermStepRec_zero_zero_zero {A : Type*} [CommRing A]
    (a b c d : ℕ → ℕ → A) (e f : ℕ → A) (isEven : Bool) :
    dpermStepRec a b c d e f isEven 0 0 0 = 1 := by
  rw [dpermStepRec, Fintype.sum_eq_single (MotzkinHistoryPath.nil 0)
    (fun ω hne ↦ by cases ω; exact False.elim (hne rfl))]
  rfl

private lemma dpermStepRec_zero_succ_zero {A : Type*} [CommRing A]
    (a b c d : ℕ → ℕ → A) (e f : ℕ → A) (isEven : Bool) (h : ℕ) :
    dpermStepRec a b c d e f isEven 0 (h + 1) 0 = 0 := by
  have hempty : IsEmpty (MotzkinHistoryPath 0 (h + 1) 0) := ⟨fun ω ↦ by cases ω⟩
  rw [dpermStepRec, Fintype.sum_empty]

private lemma dpermStepRec_succ {A : Type*} [CommRing A]
    (a b c d : ℕ → ℕ → A) (e f : ℕ → A) (isEven : Bool) (p j l : ℕ) :
    dpermStepRec a b c d e f isEven (p + 1) j l =
      (if isEven = true then ∑ ℓ ∈ Finset.range (j + 1), a ℓ (j - ℓ) else 0) *
          dpermStepRec a b c d e f (!isEven) p (j + 1) l +
        (if isEven = true then f j + ∑ ℓ ∈ Finset.range j, d ℓ (j - 1 - ℓ)
          else e j + ∑ ℓ ∈ Finset.range j, c ℓ (j - 1 - ℓ)) *
          dpermStepRec a b c d e f (!isEven) p j l +
        (match j with
          | 0 => 0
          | j' + 1 =>
            (if isEven = false then ∑ ℓ ∈ Finset.range (j' + 1), b ℓ (j' - ℓ) else 0) *
              dpermStepRec a b c d e f (!isEven) p j' l) := by
  cases j with
  | zero =>
    let _ : Fintype
        ((Σ _ : MotzkinStepLabel .up 0, MotzkinHistoryPath p (0 + 1) l) ⊕
          (Σ _ : MotzkinStepLabel .level 0, MotzkinHistoryPath p 0 l) ⊕ Empty) :=
      inferInstance
    let eqv := (MotzkinHistoryPath.equivSuccLeft p 0 l).symm
    rw [dpermStepRec,
      ← Fintype.sum_equiv eqv _ (pathDPermWeight a b c d e f isEven) (fun _ ↦ rfl)]
    simp only [Fintype.sum_sum_type, Fintype.sum_empty, add_zero, Fintype.sum_sigma]
    have h1 : ∀ (x : MotzkinStepLabel .up 0) (y : MotzkinHistoryPath p (0 + 1) l),
        pathDPermWeight a b c d e f isEven (eqv (Sum.inl ⟨x, y⟩)) =
          stepDPermWeight a b c d e f isEven x *
            pathDPermWeight a b c d e f (!isEven) y := fun _ _ ↦ rfl
    have h2 : ∀ (x : MotzkinStepLabel .level 0) (y : MotzkinHistoryPath p 0 l),
        pathDPermWeight a b c d e f isEven (eqv (Sum.inr (Sum.inl ⟨x, y⟩))) =
          stepDPermWeight a b c d e f isEven x *
            pathDPermWeight a b c d e f (!isEven) y := fun _ _ ↦ rfl
    simp_rw [h1, h2, ← Finset.mul_sum, ← Finset.sum_mul, sum_stepDPermWeight_up,
      sum_stepDPermWeight_level, dpermStepRec]
  | succ j' =>
    let _ : Fintype
        ((Σ _ : MotzkinStepLabel .up (j' + 1), MotzkinHistoryPath p (j' + 1 + 1) l) ⊕
          (Σ _ : MotzkinStepLabel .level (j' + 1), MotzkinHistoryPath p (j' + 1) l) ⊕
          (Σ _ : MotzkinStepLabel .down (j' + 1), MotzkinHistoryPath p j' l)) :=
      inferInstance
    let eqv := (MotzkinHistoryPath.equivSuccLeft p (j' + 1) l).symm
    rw [dpermStepRec,
      ← Fintype.sum_equiv eqv _ (pathDPermWeight a b c d e f isEven) (fun _ ↦ rfl)]
    simp only [Fintype.sum_sum_type, Fintype.sum_sigma]
    have h1 : ∀ (x : MotzkinStepLabel .up (j' + 1))
        (y : MotzkinHistoryPath p (j' + 1 + 1) l),
        pathDPermWeight a b c d e f isEven (eqv (Sum.inl ⟨x, y⟩)) =
          stepDPermWeight a b c d e f isEven x *
            pathDPermWeight a b c d e f (!isEven) y := fun _ _ ↦ rfl
    have h2 : ∀ (x : MotzkinStepLabel .level (j' + 1))
        (y : MotzkinHistoryPath p (j' + 1) l),
        pathDPermWeight a b c d e f isEven (eqv (Sum.inr (Sum.inl ⟨x, y⟩))) =
          stepDPermWeight a b c d e f isEven x *
            pathDPermWeight a b c d e f (!isEven) y := fun _ _ ↦ rfl
    have h3 : ∀ (x : MotzkinStepLabel .down (j' + 1))
        (y : MotzkinHistoryPath p j' l),
        pathDPermWeight a b c d e f isEven (eqv (Sum.inr (Sum.inr ⟨x, y⟩))) =
          stepDPermWeight a b c d e f isEven x *
            pathDPermWeight a b c d e f (!isEven) y := fun _ _ ↦ rfl
    simp_rw [h1, h2, h3, ← Finset.mul_sum, ← Finset.sum_mul, sum_stepDPermWeight_up,
      sum_stepDPermWeight_level, sum_stepDPermWeight_down, dpermStepRec]
    ring

private lemma dpermPosRec_zero_left {A : Type*} [CommRing A]
    (a b c d : ℕ → ℕ → A) (e f : ℕ → A) (isEven : Bool) (p l : ℕ) :
    dpermPosRec a b c d e f isEven p 0 l = 0 := by
  rw [dpermPosRec]
  refine Finset.sum_eq_zero fun ω _ ↦ ?_
  cases ω <;> simp [pathDPermPosWeight]

private lemma dpermPosRec_succ_succ {A : Type*} [CommRing A]
    (a b c d : ℕ → ℕ → A) (e f : ℕ → A) (isEven : Bool) (p h l : ℕ) :
    dpermPosRec a b c d e f isEven (p + 1) (h + 1) l =
      (if isEven = true then ∑ ℓ ∈ Finset.range (h + 2), a ℓ (h + 1 - ℓ) else 0) *
          dpermPosRec a b c d e f (!isEven) p (h + 2) l +
        (if isEven = true then f (h + 1) + ∑ ℓ ∈ Finset.range (h + 1), d ℓ (h - ℓ)
          else e (h + 1) + ∑ ℓ ∈ Finset.range (h + 1), c ℓ (h - ℓ)) *
          dpermPosRec a b c d e f (!isEven) p (h + 1) l +
        (if isEven = false then ∑ ℓ ∈ Finset.range (h + 1), b ℓ (h - ℓ) else 0) *
          dpermPosRec a b c d e f (!isEven) p h l := by
  let _ : Fintype
      ((Σ _ : MotzkinStepLabel .up (h + 1), MotzkinHistoryPath p (h + 1 + 1) l) ⊕
        (Σ _ : MotzkinStepLabel .level (h + 1), MotzkinHistoryPath p (h + 1) l) ⊕
        (Σ _ : MotzkinStepLabel .down (h + 1), MotzkinHistoryPath p h l)) :=
    inferInstance
  let eqv := (MotzkinHistoryPath.equivSuccLeft p (h + 1) l).symm
  rw [dpermPosRec,
    ← Fintype.sum_equiv eqv _ (pathDPermPosWeight a b c d e f isEven) (fun _ ↦ rfl)]
  simp only [Fintype.sum_sum_type, Fintype.sum_sigma]
  have h1 : ∀ (x : MotzkinStepLabel .up (h + 1))
      (y : MotzkinHistoryPath p (h + 1 + 1) l),
      pathDPermPosWeight a b c d e f isEven (eqv (Sum.inl ⟨x, y⟩)) =
        stepDPermWeight a b c d e f isEven x *
          pathDPermPosWeight a b c d e f (!isEven) y := fun _ _ ↦ by
    change (if 0 < h + 1 then _ else 0) = _
    simp only [Nat.zero_lt_succ, ↓reduceIte]
  have h2 : ∀ (x : MotzkinStepLabel .level (h + 1))
      (y : MotzkinHistoryPath p (h + 1) l),
      pathDPermPosWeight a b c d e f isEven (eqv (Sum.inr (Sum.inl ⟨x, y⟩))) =
        stepDPermWeight a b c d e f isEven x *
          pathDPermPosWeight a b c d e f (!isEven) y := fun _ _ ↦ by
    change (if 0 < h + 1 then _ else 0) = _
    simp only [Nat.zero_lt_succ, ↓reduceIte]
  have h3 : ∀ (x : MotzkinStepLabel .down (h + 1))
      (y : MotzkinHistoryPath p h l),
      pathDPermPosWeight a b c d e f isEven (eqv (Sum.inr (Sum.inr ⟨x, y⟩))) =
        stepDPermWeight a b c d e f isEven x *
          pathDPermPosWeight a b c d e f (!isEven) y := fun _ _ ↦ by
    change (if 0 < h + 1 then _ else 0) = _
    simp only [Nat.zero_lt_succ, ↓reduceIte]
  simp_rw [h1, h2, h3, ← Finset.mul_sum, ← Finset.sum_mul, sum_stepDPermWeight_up,
    sum_stepDPermWeight_level, sum_stepDPermWeight_down, dpermPosRec, Nat.add_sub_cancel]
  rw [show h + 1 + 1 = h + 2 by omega]
  ring

private def endParity (isEven : Bool) (p : ℕ) : Bool :=
  if Even p then isEven else !isEven

@[simp] private lemma endParity_zero (isEven : Bool) : endParity isEven 0 = isEven := by
  simp [endParity]

private lemma endParity_succ (isEven : Bool) (p : ℕ) :
    endParity (!isEven) p = endParity isEven (p + 1) := by
  by_cases hp : Even p
  · have hno : ¬ Even (p + 1) := Nat.not_even_iff_odd.mpr hp.add_one
    simp [endParity, hp, hno]
  · have hev : Even (p + 1) := (Nat.not_even_iff_odd.mp hp).add_one
    simp [endParity, hp, hev]

private lemma endParity_even (isEven : Bool) (k : ℕ) :
    endParity isEven (2 * k) = isEven := by
  simp [endParity]

private lemma endParity_odd (isEven : Bool) (k : ℕ) :
    endParity isEven (2 * k + 1) = !isEven := by
  simp [endParity]

private def dyckUpWeight {A : Type*} [CommRing A]
    (a c : ℕ → ℕ → A) (e : ℕ → A) (r : ℕ) : A :=
  if Even r then e (r / 2 + 1) + ∑ ℓ ∈ Finset.range (r / 2 + 1), c ℓ (r / 2 - ℓ)
  else ∑ ℓ ∈ Finset.range (r / 2 + 2), a ℓ (r / 2 + 1 - ℓ)

/-- Coefficient sequence `α` for the Deb–Sokal master T-fraction, shifted to 0-based indexing:
`α (2 * k)` is paper `α_{2k+1}` and `α (2 * k + 1)` is paper `α_{2k+2}`. -/
def dpermMasterTAlpha {A : Type*} [CommRing A]
    (a b c d : ℕ → ℕ → A) (e f : ℕ → A) (m : ℕ) : A :=
  if Even m then
    (∑ ℓ ∈ Finset.range (m / 2 + 1), a ℓ (m / 2 - ℓ)) *
      (∑ ℓ ∈ Finset.range (m / 2 + 1), b ℓ (m / 2 - ℓ))
  else
    (e (m / 2 + 1) + ∑ ℓ ∈ Finset.range (m / 2 + 1), c ℓ (m / 2 - ℓ)) *
      (f (m / 2 + 1) + ∑ ℓ ∈ Finset.range (m / 2 + 1), d ℓ (m / 2 - ℓ))

theorem dpermMasterTAlpha_def {A : Type*} [CommRing A]
    (a b c d : ℕ → ℕ → A) (e f : ℕ → A) (m : ℕ) :
    dpermMasterTAlpha a b c d e f m =
      if Even m then
        (∑ ℓ ∈ Finset.range (m / 2 + 1), a ℓ (m / 2 - ℓ)) *
          (∑ ℓ ∈ Finset.range (m / 2 + 1), b ℓ (m / 2 - ℓ))
      else
        (e (m / 2 + 1) + ∑ ℓ ∈ Finset.range (m / 2 + 1), c ℓ (m / 2 - ℓ)) *
          (f (m / 2 + 1) + ∑ ℓ ∈ Finset.range (m / 2 + 1), d ℓ (m / 2 - ℓ)) := rfl

@[simp] theorem dpermMasterTAlpha_two_mul {A : Type*} [CommRing A]
    (a b c d : ℕ → ℕ → A) (e f : ℕ → A) (k : ℕ) :
    dpermMasterTAlpha a b c d e f (2 * k) =
      (∑ ℓ ∈ Finset.range (k + 1), a ℓ (k - ℓ)) *
        (∑ ℓ ∈ Finset.range (k + 1), b ℓ (k - ℓ)) := by
  simp [dpermMasterTAlpha]

@[simp] theorem dpermMasterTAlpha_two_mul_add_one {A : Type*} [CommRing A]
    (a b c d : ℕ → ℕ → A) (e f : ℕ → A) (k : ℕ) :
    dpermMasterTAlpha a b c d e f (2 * k + 1) =
      (e (k + 1) + ∑ ℓ ∈ Finset.range (k + 1), c ℓ (k - ℓ)) *
        (f (k + 1) + ∑ ℓ ∈ Finset.range (k + 1), d ℓ (k - ℓ)) := by
  have hno : ¬ Even (2 * k + 1) := by simp
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp [dpermMasterTAlpha, hno, hdiv]

private lemma dyckUpWeight_two_mul {A : Type*} [CommRing A]
    (a c : ℕ → ℕ → A) (e : ℕ → A) (h : ℕ) :
    dyckUpWeight a c e (2 * h) =
      e (h + 1) + ∑ ℓ ∈ Finset.range (h + 1), c ℓ (h - ℓ) := by
  simp [dyckUpWeight]

private lemma dyckUpWeight_two_mul_add_one {A : Type*} [CommRing A]
    (a c : ℕ → ℕ → A) (e : ℕ → A) (h : ℕ) :
    dyckUpWeight a c e (2 * h + 1) =
      ∑ ℓ ∈ Finset.range (h + 2), a ℓ (h + 1 - ℓ) := by
  have hno : ¬ Even (2 * h + 1) := by simp
  have hdiv : (2 * h + 1) / 2 = h := by omega
  simp [dyckUpWeight, hno, hdiv]

private lemma prod_dyckUpWeight_mul_dpermPosRec {A : Type*} [CommRing A]
    (a b c d : ℕ → ℕ → A) (e f : ℕ → A) :
    ∀ (p : ℕ) (isEven : Bool) (h l : ℕ),
      (∏ r ∈ Finset.range (2 * h + bif isEven then 1 else 0), dyckUpWeight a c e r) *
          dpermPosRec a b c d e f isEven p (h + 1) (l + 1) =
        (∏ r ∈ Finset.range (2 * l + bif endParity isEven p then 1 else 0), dyckUpWeight a c e r) *
          motzkinWeightSum (fun _ ↦ 0)
            (fun y ↦ match y with | 0 => 0 | y' + 1 => dpermMasterTAlpha a b c d e f (y' + 1))
            p (2 * h + bif isEven then 1 else 0)
            (2 * l + bif endParity isEven p then 1 else 0)
  | 0, isEven, h, l => by
    rw [endParity_zero, motzkinWeightSum_zero]
    by_cases hhl : h = l
    · subst hhl
      rw [dpermPosRec, Fintype.sum_eq_single (MotzkinHistoryPath.nil (h + 1))
        (fun ω hne ↦ by cases ω; exact False.elim (hne rfl))]
      simp [pathDPermPosWeight]
    · have hempty : IsEmpty (MotzkinHistoryPath 0 (h + 1) (l + 1)) :=
        ⟨fun ω ↦ by cases ω; exact hhl (Nat.succ.inj rfl)⟩
      simp [dpermPosRec, hhl]
  | p + 1, isEven, h, l => by
    let U := dyckUpWeight a c e
    let α := dpermMasterTAlpha a b c d e f
    let lam : ℕ → A := fun y ↦ match y with | 0 => 0 | y' + 1 => α (y' + 1)
    let z : ℕ := 2 * l + bif endParity isEven (p + 1) then 1 else 0
    have hz : z = 2 * l + bif endParity (!isEven) p then 1 else 0 := by
      simp [z, endParity_succ]
    rw [dpermPosRec_succ_succ]
    cases isEven with
    | false =>
      simp only [Bool.not_false] at hz
      simp only [Bool.false_eq_true, Bool.not_false, eq_self, ↓reduceIte, zero_mul, zero_add]
      change (∏ r ∈ Finset.range (2 * h), U r) * _ =
        (∏ r ∈ Finset.range z, U r) * motzkinWeightSum (fun _ ↦ 0) lam (p + 1) (2 * h) z
      rw [mul_add]
      have hup_prod :
          (∏ r ∈ Finset.range (2 * h), U r) *
              (e (h + 1) + ∑ ℓ ∈ Finset.range (h + 1), c ℓ (h - ℓ)) =
            ∏ r ∈ Finset.range (2 * h + 1), U r := by
        rw [Finset.prod_range_succ]
        dsimp only [U]
        rw [dyckUpWeight_two_mul]
      have ih_up := prod_dyckUpWeight_mul_dpermPosRec a b c d e f p true h l
      simp only [Bool.cond_true] at ih_up
      rw [← mul_assoc, hup_prod, ih_up, ← hz]
      cases h with
      | zero =>
        rw [dpermPosRec_zero_left]
        simp [motzkinWeightSum_succ_left]
        rfl
      | succ h' =>
        have ih_dn := prod_dyckUpWeight_mul_dpermPosRec a b c d e f p true h' l
        simp only [Bool.cond_true] at ih_dn
        have hdn_prod :
            (∏ r ∈ Finset.range (2 * (h' + 1)), U r) *
                (∑ ℓ ∈ Finset.range (h' + 2), b ℓ (h' + 1 - ℓ)) =
              lam (2 * h' + 1 + 1) * (∏ r ∈ Finset.range (2 * h' + 1), U r) := by
          have heq : 2 * (h' + 1) = (2 * h' + 1) + 1 := by omega
          have hαeq : dpermMasterTAlpha a b c d e f (2 * h' + 1 + 1) =
              dpermMasterTAlpha a b c d e f (2 * (h' + 1)) := congrArg _ (by omega)
          change _ = dpermMasterTAlpha a b c d e f (2 * h' + 1 + 1) *
            (∏ r ∈ Finset.range (2 * h' + 1), U r)
          rw [heq, Finset.prod_range_succ (n := 2 * h' + 1), hαeq, dpermMasterTAlpha_two_mul]
          simp only [dyckUpWeight_two_mul_add_one, U]
          ring
        rw [← mul_assoc, hdn_prod, mul_assoc, ih_dn, ← hz,
          show 2 * (h' + 1) = (2 * h' + 1) + 1 by omega, motzkinWeightSum_succ_left]
        simp only [zero_mul, add_zero]
        ring
    | true =>
      simp only [Bool.not_true] at hz
      simp only [Bool.true_eq_false, Bool.not_true, eq_self, ↓reduceIte, zero_mul, add_zero]
      change (∏ r ∈ Finset.range (2 * h + 1), U r) * _ =
        (∏ r ∈ Finset.range z, U r) * motzkinWeightSum (fun _ ↦ 0) lam (p + 1) (2 * h + 1) z
      rw [mul_add]
      have hup_prod :
          (∏ r ∈ Finset.range (2 * h + 1), U r) *
              (∑ ℓ ∈ Finset.range (h + 2), a ℓ (h + 1 - ℓ)) =
            ∏ r ∈ Finset.range (2 * (h + 1)), U r := by
        have heq : 2 * (h + 1) = (2 * h + 1) + 1 := by omega
        rw [heq, Finset.prod_range_succ (n := 2 * h + 1)]
        dsimp only [U]
        rw [dyckUpWeight_two_mul_add_one]
      have hdn_prod :
          (∏ r ∈ Finset.range (2 * h + 1), U r) *
              (f (h + 1) + ∑ ℓ ∈ Finset.range (h + 1), d ℓ (h - ℓ)) =
            lam (2 * h + 1) * (∏ r ∈ Finset.range (2 * h), U r) := by
        rw [Finset.prod_range_succ]
        simp only [lam, α, dpermMasterTAlpha_two_mul_add_one, dyckUpWeight_two_mul, U]
        ring
      have ih_up := prod_dyckUpWeight_mul_dpermPosRec a b c d e f p false (h + 1) l
      have ih_dn := prod_dyckUpWeight_mul_dpermPosRec a b c d e f p false h l
      simp only [Bool.cond_false, add_zero] at ih_up ih_dn
      rw [← mul_assoc, hup_prod, ih_up, ← mul_assoc, hdn_prod, mul_assoc, ih_dn, ← hz,
        motzkinWeightSum_succ_left]
      simp only [zero_mul, add_zero]
      have heq2 : 2 * h + 1 + 1 = 2 * (h + 1) := by omega
      rw [heq2]
      ring

private lemma dpermStepRec_pos_eq_antidiagonal {A : Type*} [CommRing A]
    (a b c d : ℕ → ℕ → A) (e f : ℕ → A) :
    ∀ (p : ℕ) (isEven : Bool) (h : ℕ),
      dpermStepRec a b c d e f isEven (p + 1) (h + 1) 0 =
        ∑ ab ∈ Finset.antidiagonal p,
          dpermPosRec a b c d e f isEven ab.1 (h + 1) 1 *
            ((if endParity isEven ab.1 = false then b 0 0 else 0) *
              dpermStepRec a b c d e f true ab.2 0 0)
  | 0, isEven, h => by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_one]
    simp only [endParity_zero, dpermStepRec_succ, dpermStepRec_zero_succ_zero, mul_zero, zero_add]
    have hpos0 : dpermPosRec a b c d e f isEven 0 (h + 1) 1 = if h = 0 then 1 else 0 := by
      by_cases hh : h = 0
      · subst hh
        rw [dpermPosRec, Fintype.sum_eq_single (MotzkinHistoryPath.nil 1)
          (fun ω hne ↦ by cases ω; exact False.elim (hne rfl))]
        simp [pathDPermPosWeight]
      · have hempty : IsEmpty (MotzkinHistoryPath 0 (h + 1) 1) :=
          ⟨fun ω ↦ by cases ω; exact hh (by omega)⟩
        simp [dpermPosRec, hh]
    rw [hpos0, dpermStepRec_zero_zero_zero]
    cases isEven with
    | false =>
      cases h with
      | zero => simp [dpermStepRec_zero_zero_zero]
      | succ h' => simp [dpermStepRec_zero_succ_zero]
    | true =>
      cases h with
      | zero => simp
      | succ h' => simp
  | p + 1, isEven, h => by
    rw [Finset.Nat.sum_antidiagonal_succ, endParity_zero]
    have h0term :
        dpermPosRec a b c d e f isEven 0 (h + 1) 1 *
            ((if isEven = false then b 0 0 else 0) * dpermStepRec a b c d e f true (p + 1) 0 0) =
          if isEven = false ∧ h = 0 then b 0 0 * dpermStepRec a b c d e f true (p + 1) 0 0
          else 0 := by
      by_cases hh : h = 0
      · subst hh
        have hpos : dpermPosRec a b c d e f isEven 0 1 1 = 1 := by
          rw [dpermPosRec, Fintype.sum_eq_single (MotzkinHistoryPath.nil 1)
            (fun ω hne ↦ by cases ω; exact False.elim (hne rfl))]
          simp [pathDPermPosWeight]
        cases isEven <;> simp [hpos]
      · have hempty : IsEmpty (MotzkinHistoryPath 0 (h + 1) 1) :=
          ⟨fun ω ↦ by cases ω; exact hh (by omega)⟩
        simp [dpermPosRec, hh]
    rw [h0term, dpermStepRec_succ]
    simp_rw [dpermPosRec_succ_succ, ← endParity_succ isEven]
    have hsplit :
        ∑ ab ∈ Finset.antidiagonal p,
            ((if isEven = true then ∑ ℓ ∈ Finset.range (h + 2), a ℓ (h + 1 - ℓ) else 0) *
                  dpermPosRec a b c d e f (!isEven) ab.1 (h + 2) 1 +
                (if isEven = true then f (h + 1) + ∑ ℓ ∈ Finset.range (h + 1), d ℓ (h - ℓ)
                  else e (h + 1) + ∑ ℓ ∈ Finset.range (h + 1), c ℓ (h - ℓ)) *
                  dpermPosRec a b c d e f (!isEven) ab.1 (h + 1) 1 +
                (if isEven = false then ∑ ℓ ∈ Finset.range (h + 1), b ℓ (h - ℓ) else 0) *
                  dpermPosRec a b c d e f (!isEven) ab.1 h 1) *
              ((if endParity (!isEven) ab.1 = false then b 0 0 else 0) *
                dpermStepRec a b c d e f true ab.2 0 0) =
          (if isEven = true then ∑ ℓ ∈ Finset.range (h + 2), a ℓ (h + 1 - ℓ) else 0) *
              dpermStepRec a b c d e f (!isEven) (p + 1) (h + 2) 0 +
            (if isEven = true then f (h + 1) + ∑ ℓ ∈ Finset.range (h + 1), d ℓ (h - ℓ)
              else e (h + 1) + ∑ ℓ ∈ Finset.range (h + 1), c ℓ (h - ℓ)) *
              dpermStepRec a b c d e f (!isEven) (p + 1) (h + 1) 0 +
            (if isEven = false then ∑ ℓ ∈ Finset.range (h + 1), b ℓ (h - ℓ) else 0) *
              (match h with
                | 0 => 0
                | h' + 1 => dpermStepRec a b c d e f (!isEven) (p + 1) (h' + 1) 0) := by
      have ih_up := dpermStepRec_pos_eq_antidiagonal a b c d e f p (!isEven) (h + 1)
      have ih_lv := dpermStepRec_pos_eq_antidiagonal a b c d e f p (!isEven) h
      simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      rw [← ih_up, ← ih_lv]
      cases h with
      | zero => simp [dpermPosRec_zero_left]
      | succ h' =>
        have ih_dn := dpermStepRec_pos_eq_antidiagonal a b c d e f p (!isEven) h'
        rw [← ih_dn]
    rw [hsplit]
    cases isEven <;> cases h <;> simp
    ring

/-- **Deb–Sokal first master T-fraction for D-permutations
(`\cite[Theorem~3.11]{Deb-Sokal_genocchi}`)**: ordinary generating series for
`dpermMasterPoly a b c d e f 1` as a formal T-fraction in `A⟦X⟧`. -/
theorem dpermMasterTFraction_one {A : Type*} [CommRing A]
    (a b c d : ℕ → ℕ → A) (e f : ℕ → A) :
    PowerSeries.mk (fun n ↦ dpermMasterPoly a b c d e f 1 n) =
      PowerSeries.tFraction
        (dpermMasterTAlpha a b c d e f) (fun k ↦ if k = 0 then e 0 * f 0 else 0) := by
  let α : ℕ → A := dpermMasterTAlpha a b c d e f
  let F : A⟦X⟧ := PowerSeries.mk (fun n ↦ dpermMasterPoly a b c d e f 1 n)
  have hD_eq : ∀ n : ℕ,
      dpermMasterPoly a b c d e f 1 n = dpermStepRec a b c d e f true (2 * n) 0 0 :=
    fun n ↦ by
      rw [dpermMasterPoly]
      let S := dpermFinset n
      rw [← Finset.sum_coe_sort S]
      let eqv₁ : S ≃ {σ : Perm (Fin (2 * n)) // IsDPerm σ} :=
        Equiv.subtypeEquivRight (fun σ ↦ mem_dpermFinset_iff σ)
      rw [Fintype.sum_equiv (eqv₁.trans (dpermEquivMotzkinHistory n)) _
        (fun ω ↦ ω.1.dpermWeight a b c d e f true)
        (fun σ ↦ by
          simp only [one_pow, one_mul]
          exact (dpermWeight_historyOfPerm a b c d e f σ.1).symm)]
      rw [dpermStepRec, ← Fintype.sum_subtype_add_sum_subtype
        (fun ω : MotzkinHistoryPath (2 * n) 0 0 ↦ ω.IsDPerm true)]
      have htrue :
          ∑ ω : {ω : MotzkinHistoryPath (2 * n) 0 0 // ω.IsDPerm true},
              pathDPermWeight a b c d e f true ω.1 =
            ∑ ω : {ω : MotzkinHistoryPath (2 * n) 0 0 // ω.IsDPerm true},
              ω.1.dpermWeight a b c d e f true :=
        Finset.sum_congr rfl fun ω _ ↦ by
          rw [pathDPermWeight_eq_ite]
          simp only [ω.2, ↓reduceIte]
      have hfalse :
          ∑ ω : {ω : MotzkinHistoryPath (2 * n) 0 0 // ¬ ω.IsDPerm true},
              pathDPermWeight a b c d e f true ω.1 = 0 :=
        Finset.sum_eq_zero fun ω _ ↦ by
          rw [pathDPermWeight_eq_ite]
          simp only [ω.2, ↓reduceIte]
      rw [htrue, hfalse, add_zero]
  have hrec0 : dpermStepRec a b c d e f true 0 0 0 = 1 :=
    dpermStepRec_zero_zero_zero a b c d e f true
  have hrec_succ : ∀ n : ℕ,
      dpermStepRec a b c d e f true (2 * (n + 1)) 0 0 =
        (e 0 * f 0) * dpermStepRec a b c d e f true (2 * n) 0 0 +
          α 0 * ∑ jk ∈ Finset.antidiagonal n,
            PowerSeries.coeff jk.1 (dyckGeneratingSeries (fun k ↦ α (k + 1))) *
              dpermStepRec a b c d e f true (2 * jk.2) 0 0 := by
    intro n
    have hstep0 :
        dpermStepRec a b c d e f true (2 * n + 2) 0 0 =
          a 0 0 * dpermStepRec a b c d e f false (2 * n + 1) 1 0 +
            f 0 * dpermStepRec a b c d e f false (2 * n + 1) 0 0 := by
      rw [dpermStepRec_succ]
      simp
    have hstep1 :
        dpermStepRec a b c d e f false (2 * n + 1) 0 0 =
          e 0 * dpermStepRec a b c d e f true (2 * n) 0 0 := by
      rw [dpermStepRec_succ]
      simp
    have hanti := dpermStepRec_pos_eq_antidiagonal a b c d e f (2 * n) false 0
    have hdyck : ∀ k : ℕ,
        dpermPosRec a b c d e f false (2 * k) 1 1 =
          PowerSeries.coeff k (dyckGeneratingSeries (fun j ↦ α (j + 1))) := by
      intro k
      have hmul := prod_dyckUpWeight_mul_dpermPosRec a b c d e f (2 * k) false 0 0
      simp only [Nat.mul_zero, Bool.cond_false, Nat.add_zero, Finset.range_zero, Finset.prod_empty,
        one_mul, endParity_even] at hmul
      rw [hmul, coeff_dyckGeneratingSeries]
      rfl
    have hsum_even_odd : ∀ (f' : ℕ → A) (m : ℕ),
        (∀ j, f' (2 * j + 1) = 0) →
        ∑ x ∈ Finset.range (2 * m + 1), f' x = ∑ y ∈ Finset.range (m + 1), f' (2 * y) := by
      intro f' m hodd
      induction m with
      | zero => simp
      | succ m ih =>
        rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by omega, Finset.sum_range_succ,
          Finset.sum_range_succ, hodd m, add_zero, ih]
        conv_rhs => rw [Finset.sum_range_succ]
        rfl
    have hsplit_odd :
        ∑ ab ∈ Finset.antidiagonal (2 * n),
            dpermPosRec a b c d e f false ab.1 1 1 *
              ((if endParity false ab.1 = false then b 0 0 else 0) *
                dpermStepRec a b c d e f true ab.2 0 0) =
          b 0 0 * ∑ jk ∈ Finset.antidiagonal n,
            PowerSeries.coeff jk.1 (dyckGeneratingSeries (fun j ↦ α (j + 1))) *
              dpermStepRec a b c d e f true (2 * jk.2) 0 0 := by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
      rw [hsum_even_odd _ n (fun j ↦ by simp [endParity_odd])]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [endParity_even]
      simp only [↓reduceIte, show 2 * n - 2 * y = 2 * (n - y) by omega, hdyck y]
      ring
    have hα0 : α 0 = a 0 0 * b 0 0 := by
      simp [α, dpermMasterTAlpha]
    rw [show 2 * (n + 1) = 2 * n + 2 by omega, hstep0, hstep1, hanti, hsplit_odd, hα0]
    ring
  refine eq_tFraction_of_mul_one_sub_dyckGeneratingSeries ?_
  have hF_series :
      F = 1 + PowerSeries.C (e 0 * f 0) * PowerSeries.X * F +
        PowerSeries.C (α 0) * PowerSeries.X * dyckGeneratingSeries (fun k ↦ α (k + 1)) * F := by
    ext n
    cases n with
    | zero =>
      simp only [F, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_one, ↓reduceIte]
      have hz1 : PowerSeries.coeff 0 (PowerSeries.C (e 0 * f 0) * PowerSeries.X * F) = 0 := by
        simp [PowerSeries.coeff_zero_eq_constantCoeff]
      have hz2 : PowerSeries.coeff 0 (PowerSeries.C (α 0) * PowerSeries.X *
          dyckGeneratingSeries (fun k ↦ α (k + 1)) * F) = 0 := by
        simp [PowerSeries.coeff_zero_eq_constantCoeff]
      rw [hz1, hz2, add_zero, add_zero, hD_eq 0, mul_zero, hrec0]
    | succ n =>
      rw [map_add, map_add, PowerSeries.coeff_one]
      simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add]
      have h1 :
          PowerSeries.coeff (n + 1) (PowerSeries.C (e 0 * f 0) * PowerSeries.X * F) =
            (e 0 * f 0) * dpermStepRec a b c d e f true (2 * n) 0 0 := by
        rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
        simp [F, hD_eq n]
      have h2 :
          PowerSeries.coeff (n + 1)
              (PowerSeries.C (α 0) * PowerSeries.X * dyckGeneratingSeries (fun k ↦ α (k + 1)) * F) =
            α 0 * ∑ jk ∈ Finset.antidiagonal n,
              PowerSeries.coeff jk.1 (dyckGeneratingSeries (fun k ↦ α (k + 1))) *
                dpermStepRec a b c d e f true (2 * jk.2) 0 0 := by
        rw [mul_assoc (PowerSeries.C (α 0)), mul_assoc (PowerSeries.C (α 0)),
          PowerSeries.coeff_C_mul, mul_assoc PowerSeries.X, PowerSeries.coeff_succ_X_mul,
          PowerSeries.coeff_mul]
        refine congrArg (α 0 * ·) (Finset.sum_congr rfl fun jk _ ↦ ?_)
        simp [F, hD_eq jk.2]
      rw [h1, h2, PowerSeries.coeff_mk, hD_eq (n + 1), hrec_succ n]
  linear_combination hF_series

end DPermMasterTFractionOne

end Papers.arxiv_2306_11500
