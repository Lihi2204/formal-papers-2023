module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sören von der Gracht, Eddie Nijholt, Bob
   Rink, "Higher order interactions lead to "reluctant" synchrony breaking", arXiv:2311.17186,
   https://arxiv.org/abs/2311.17186, DOI: https://doi.org/10.1098/rspa.2023.0945. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_17186.AuxImplicitBranch
public import Papers.arxiv_2311_17186.CascadeStability
public import Papers.arxiv_2311_17186.FirstExample
public import Papers.arxiv_2311_17186.Hypernetwork
public import Papers.arxiv_2311_17186.PitchforkCore
public import Papers.arxiv_2311_17186.PuiseuxAsymptotics
public import Papers.arxiv_2311_17186.SymmetricJetGenericity

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Finsupp.Basic

/-!
# Generic Reluctant Synchrony-Breaking Bifurcations in Augmented Hypernetworks

Formalizes polynomial dependence of auxiliary Puiseux coefficients on finite half-symmetric jets,
open-dense genericity on `Hypernetwork.AuxJetSpace`, the main augmented reluctant bifurcation
theorem (Theorem 4.2) together with its partial-core generalization
(Remark 5), the auxiliary sign-flip steady-state equivalence and
stability dichotomy (Remark 2), and cubic $O(\lambda^3)$ reluctant splitting for three-node
linear-order cores (Example 4.3) with concrete hypernetwork non-vacuity instantiations from
Section 4 of Sören von der Gracht, Eddie Nijholt, and Bob Rink, *Higher order interactions lead to
"reluctant" synchrony breaking* (`arXiv:2311.17186v3`), under standard Lean axioms.

## Main declarations

- **Polynomial jet dependence and open-dense genericity**:
  `Hypernetwork.exists_auxJetCoeffPoly`, `Hypernetwork.exists_open_dense_auxJet_reluctant`.
- **Partial-core and full-core reluctant bifurcation theorems (Theorem 4.2 & Remark 5)**:
  `Hypernetwork.eventually_isAsympStable_augParamScalarField_iff`,
  `Hypernetwork.exists_open_dense_reluctantBifurcation_partialAugmented`,
  `Hypernetwork.exists_open_dense_reluctantBifurcation_augmented`,
  `Hypernetwork.exists_open_dense_reluctantBifurcation_augmented_paperHatOrder`.
- **Sign-flip steady-state equivalence and stability dichotomy (Remark 2)**:
  `Hypernetwork.isAdmissibleAuxResponse_neg`,
  `Hypernetwork.augParamScalarField_neg_aux_inl`,
  `Hypernetwork.augParamScalarField_neg_aux_inr`,
  `Hypernetwork.augParamScalarField_neg_aux_eq_zero_iff`,
  `Hypernetwork.eventually_augParamScalarField_neg_aux_eq_zero_iff`,
  `Hypernetwork.eventually_isAsympStable_augParamScalarField_or_neg`.
- **Cubic reluctant splitting on three-node linear-order cores & non-vacuity (Example 4.3)**:
  `Hypernetwork.example_cubic_reluctant_orders`,
  `Hypernetwork.example_cubic_reluctant_orders_of_contDiffAt`,
  `Hypernetwork.exists_open_dense_cubic_reluctantBifurcation`,
  `Hypernetwork.firstExCore_exists_open_dense_cubic_reluctantBifurcation`,
  `Hypernetwork.ex2Core_exists_open_dense_reluctantBifurcation`.

## Source correspondence

- Theorem 4.2 and proof (`\label{eq:iterativesolve}` through
  `\label{eq:toshowdiffpowersyy}`, `main.tex` lines 501–516 and 715–751):
  `Hypernetwork.exists_auxJetCoeffPoly`, `Hypernetwork.exists_open_dense_auxJet_reluctant`,
  `Hypernetwork.eventually_isAsympStable_augParamScalarField_iff`,
  `Hypernetwork.exists_open_dense_reluctantBifurcation_augmented`,
  `Hypernetwork.exists_open_dense_reluctantBifurcation_augmented_paperHatOrder`.
- Remark 2 (`main.tex` lines 517–521): `Hypernetwork.augParamScalarField_neg_aux_inr`,
  `Hypernetwork.augParamScalarField_neg_aux_eq_zero_iff`,
  `Hypernetwork.eventually_isAsympStable_augParamScalarField_or_neg`.
- Example 4.3 (`main.tex` lines 525–541): `Hypernetwork.example_cubic_reluctant_orders`,
  `Hypernetwork.example_cubic_reluctant_orders_of_contDiffAt`,
  `Hypernetwork.exists_open_dense_cubic_reluctantBifurcation`,
  `Hypernetwork.firstExCore_exists_open_dense_cubic_reluctantBifurcation`.
- Remark 5 (`\label{remk:firstclosing}`, `main.tex` lines 770–777):
  `Hypernetwork.exists_open_dense_reluctantBifurcation_partialAugmented`.

## Formalization Notes

- **Generic auxiliary component exponent $\tilde{p}$ vs. $\hat{p}$ in Theorem 4.2
  (`arXiv:2311.17186v3`, lines 508–511 and 660–662)**:
  Theorem 4.2 states $y_0(\lambda), y_1(\lambda) \sim \lambda^{\hat{p}}$ with
  $\hat{p} = \min(\min_i s_i, 1)$ (`Hypernetwork.paperHatOrder`). When $\min_i s_i < 1$ and the
  leading core sum $\sum_{i=0}^k x_i(\lambda)$ cancels at order $\min_i s_i$ — as occurs on the
  disconnected pitchfork branch $x^+(\lambda) = (\sqrt{\lambda}, -\sqrt{\lambda}, 0)$ of
  Example 5.1, where $\hat{p} = 1/2$ while $x_0 + x_1 + x_2 = 0$ —
  half-permutation symmetry annihilates the linear $X$-term on both slices for every admissible
  $F$, forcing $y_s(\lambda) = O(\lambda^1)$
  (`Hypernetwork.not_hasAsymptoticPower_paperHatOrder_ex2BranchPos` in `PitchforkCore.lean`). The
  exact generic auxiliary component exponent is
  `Hypernetwork.genericComponentOrder x` $= \min(s_\Sigma, \min(2 \min_i s_i, 1)) < \bar{p}$, proved
  for all fully synchrony-breaking Puiseux branches in
  `Hypernetwork.exists_open_dense_reluctantBifurcation_augmented`, while
  `Hypernetwork.exists_open_dense_reluctantBifurcation_augmented_paperHatOrder` recovers
  `paperHatOrder x` whenever `genericComponentOrder x = paperHatOrder x` (in particular whenever
  $1 \le \min_i s_i$ or $\sum_i x_i(\lambda) \sim \lambda^{\min_i s_i}$).
-/

public section

open Filter Finset Asymptotics
open scoped ContDiff Topology BigOperators

namespace Papers.arxiv_2311_17186.Hypernetwork

/-! ### 1. Polynomial Jet Dependence and Open-Dense Genericity on `AuxJetSpace` -/

section JetGenericity

private lemma tendsto_rpow_nhdsGT {r : ℝ} (hr : 0 < r) :
    Tendsto (fun lam : ℝ ↦ lam ^ r) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  simpa [Real.zero_rpow hr.ne'] using
    (Real.continuousAt_rpow_const 0 r (Or.inr hr.le)).tendsto.mono_left nhdsWithin_le_nhds

private lemma eventually_pos_nhdsGT : ∀ᶠ lam : ℝ in 𝓝[>] (0 : ℝ), 0 < lam :=
  eventually_mem_nhdsWithin

private lemma isLittleO_rpow_gt {p q : ℝ} (hpq : p < q) :
    (fun lam : ℝ ↦ lam ^ q) =o[𝓝[>] (0 : ℝ)] (fun lam : ℝ ↦ lam ^ p) :=
  isLittleO_of_tendsto'
    (eventually_pos_nhdsGT.mono fun _ hlam h0 ↦ absurd h0 (Real.rpow_pos_of_pos hlam p).ne')
    ((tendsto_rpow_nhdsGT (sub_pos.mpr hpq)).congr' <|
      eventually_pos_nhdsGT.mono fun _ hlam ↦ Real.rpow_sub hlam q p)

private lemma isBigO_rpow_ge {p q : ℝ} (hpq : p ≤ q) :
    (fun lam : ℝ ↦ lam ^ q) =O[𝓝[>] (0 : ℝ)] (fun lam : ℝ ↦ lam ^ p) :=
  hpq.eq_or_lt.elim (fun h ↦ h ▸ isBigO_refl _ _) fun hlt ↦ (isLittleO_rpow_gt hlt).isBigO

private lemma fin2_eq_zero_or_one : ∀ s : Fin 2, s = 0 ∨ s = 1
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl

private abbrev SliceExpR (k K : ℕ) : Type := (EvenPerm (k + 1) × Fin k) → Fin (K + 1)

private noncomputable def sliceExpFinsupp {k K : ℕ} (e : SliceExpR k K) :
    (EvenPerm (k + 1) × Fin k) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun u ↦ (e u).1)

private lemma evalHalfPoly_auxJetSlicePoly_eq_sum {k K : ℕ} (J : AuxJetSpace k K) (l m : ℕ)
    (X : EvenPerm (k + 1) → Fin k → ℝ) :
    evalHalfPoly (auxJetSlicePoly k K J l m) X =
      ∑ e : SliceExpR k K,
        MvPolynomial.eval J (auxJetSliceCoeffPoly k K l m (sliceExpFinsupp e)) *
          ∏ u : EvenPerm (k + 1) × Fin k, (X u.1 u.2) ^ (e u).1 := by
  classical
  let Q := auxJetSlicePoly k K J l m
  have hdeg : Q.totalDegree ≤ K := totalDegree_auxJetSlicePoly_le k K J l m
  rw [evalHalfPoly_apply, MvPolynomial.eval_eq]
  have hprod_eq : ∀ e : SliceExpR k K,
      (∏ u ∈ (sliceExpFinsupp e).support, Function.uncurry X u ^ sliceExpFinsupp e u) =
        ∏ u : EvenPerm (k + 1) × Fin k, (X u.1 u.2) ^ (e u).1 := fun e ↦ by
    have hsub := Finset.prod_subset (Finset.subset_univ (sliceExpFinsupp e).support)
      (f := fun u ↦ Function.uncurry X u ^ sliceExpFinsupp e u) fun u _ hnot ↦ by
        rw [Finsupp.notMem_support_iff.mp hnot, pow_zero]
    rw [hsub]
    exact Finset.prod_congr rfl fun ⟨_, _⟩ _ ↦ by simp [sliceExpFinsupp]
  have hinj : Function.Injective (sliceExpFinsupp (k := k) (K := K)) := fun e₁ e₂ h ↦ by
    ext u
    simpa [sliceExpFinsupp] using
      congr_arg (fun f : (EvenPerm (k + 1) × Fin k) →₀ ℕ ↦ f u) h
  have hsub_supp : Q.support ⊆ Finset.univ.image (sliceExpFinsupp (k := k) (K := K)) := by
    intro d hd
    have hub : ∀ u, d u < K + 1 := fun u ↦ by
      by_cases hu : u ∈ d.support
      · exact Nat.lt_succ_of_le
          ((Finset.single_le_sum (f := fun x ↦ d x) (fun _ _ ↦ Nat.zero_le _) hu).trans
            ((MvPolynomial.le_totalDegree hd).trans hdeg))
      · rw [Finsupp.notMem_support_iff.mp hu]; exact Nat.succ_pos K
    refine Finset.mem_image.mpr ⟨fun u ↦ ⟨d u, hub u⟩, Finset.mem_univ _, ?_⟩
    ext u; simp [sliceExpFinsupp]
  rw [Finset.sum_subset hsub_supp fun d _ hnot ↦ by
      rw [Finsupp.notMem_support_iff.mp hnot, zero_mul],
    Finset.sum_image fun _ _ _ _ h ↦ hinj h]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [hprod_eq e, ← coeff_auxJetSlicePoly]

private lemma sum_pow_eq_sum_pi {α : Type*} [Fintype α] (f : α → ℝ) :
    ∀ l : ℕ, (∑ a : α, f a) ^ l = ∑ g : Fin l → α, ∏ j : Fin l, f (g j)
  | 0 => by simp
  | l + 1 => by
    rw [_root_.pow_succ', sum_pow_eq_sum_pi f l, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Fintype.sum_prod_type', ← (Fin.consEquiv (fun _ : Fin (l + 1) ↦ α)).sum_comp]
    exact Finset.sum_congr rfl fun g _ ↦ by
      dsimp [Fin.consEquiv]; rw [Fin.prod_univ_succ]; rfl

private lemma hasGridExpansion_rpow_mem {Υ : Finset ℝ} {pBar q : ℝ}
    (hΥ : IsExponentGrid Υ pBar) (hq : q ∈ Υ) :
    HasGridExpansion Υ pBar (fun lam ↦ lam ^ q) :=
  ⟨hΥ, fun p ↦ if p = q then 1 else 0, 1, zero_lt_one,
    (isBigO_zero (fun lam : ℝ ↦ lam ^ (pBar + 1)) (𝓝[>] 0)).congr_left fun lam ↦ by
      have hs : ∑ p ∈ Υ, (if p = q then (1 : ℝ) else 0) * lam ^ p = lam ^ q := by simp [hq]
      linarith⟩

private lemma hasGridExpansion_sum {ι : Type*} {Υ : Finset ℝ} {pBar : ℝ}
    (hΥ : IsExponentGrid Υ pBar) (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, HasGridExpansion Υ pBar (f i)) :
    HasGridExpansion Υ pBar (fun lam ↦ ∑ i ∈ s, f i lam) := by
  induction s using Finset.cons_induction with
  | empty => simpa using HasGridExpansion.zero hΥ
  | cons a t _ ih =>
    simpa only [Finset.sum_cons] using (hf a (Finset.mem_cons_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma gridCoeff_sum {ι : Type*} {Υ : Finset ℝ} {pBar : ℝ}
    (hΥ : IsExponentGrid Υ pBar) (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, HasGridExpansion Υ pBar (f i)) (p : ℝ) :
    gridCoeff Υ pBar (fun lam ↦ ∑ i ∈ s, f i lam) p =
      ∑ i ∈ s, gridCoeff Υ pBar (f i) p := by
  induction s using Finset.cons_induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact gridCoeff_zero Υ pBar p
  | cons a t _ ih =>
    have htail : HasGridExpansion Υ pBar (fun lam ↦ ∑ i ∈ t, f i lam) :=
      hasGridExpansion_sum hΥ t fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    simp only [Finset.sum_cons]
    rw [gridCoeff_add (hf a (Finset.mem_cons_self a t)) htail,
      ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)]

private def IsConstOneOrGrid (Υ : Finset ℝ) (pBar : ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ lam, f lam = 1) ∨ HasGridExpansion Υ pBar f

private lemma IsConstOneOrGrid.mul {Υ : Finset ℝ} {pBar : ℝ}
    (hΥ : IsClosedExponentGrid Υ pBar) (hpBar : 0 < pBar) {f g : ℝ → ℝ}
    (hf : IsConstOneOrGrid Υ pBar f) (hg : IsConstOneOrGrid Υ pBar g) :
    IsConstOneOrGrid Υ pBar (fun lam ↦ f lam * g lam) := by
  rcases hf with hf1 | hfg <;> rcases hg with hg1 | hgg
  · exact Or.inl fun lam ↦ by simp [hf1 lam, hg1 lam]
  · exact Or.inr (hgg.congr_eventuallyEq (Eventually.of_forall fun lam ↦ by simp [hf1 lam]))
  · exact Or.inr (hfg.congr_eventuallyEq (Eventually.of_forall fun lam ↦ by simp [hg1 lam]))
  · exact Or.inr (hfg.mul hgg hΥ hpBar)

private lemma HasGridExpansion.mul_constOneOrGrid {Υ : Finset ℝ} {pBar : ℝ}
    (hΥ : IsClosedExponentGrid Υ pBar) (hpBar : 0 < pBar) {f g : ℝ → ℝ}
    (hf : HasGridExpansion Υ pBar f) (hg : IsConstOneOrGrid Υ pBar g) :
    HasGridExpansion Υ pBar (fun lam ↦ f lam * g lam) :=
  hg.elim (fun hg1 ↦ hf.congr_eventuallyEq (Eventually.of_forall fun lam ↦ by simp [hg1 lam]))
    fun hgg ↦ hf.mul hgg hΥ hpBar

private lemma isConstOneOrGrid_prod {ι : Type*} {Υ : Finset ℝ} {pBar : ℝ}
    (hΥ : IsClosedExponentGrid Υ pBar) (hpBar : 0 < pBar) (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, IsConstOneOrGrid Υ pBar (f i)) :
    IsConstOneOrGrid Υ pBar (fun lam ↦ ∏ i ∈ s, f i lam) := by
  induction s using Finset.cons_induction with
  | empty => exact Or.inl fun _ ↦ by simp
  | cons a t _ ih =>
    simpa only [Finset.prod_cons] using (hf a (Finset.mem_cons_self a t)).mul hΥ hpBar
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma hasGridExpansion_prod_of_exists {ι : Type*} {Υ : Finset ℝ} {pBar : ℝ}
    (hΥ : IsClosedExponentGrid Υ pBar) (hpBar : 0 < pBar) (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, IsConstOneOrGrid Υ pBar (f i))
    {i₀ : ι} (hi₀ : i₀ ∈ s) (hgi₀ : HasGridExpansion Υ pBar (f i₀)) :
    HasGridExpansion Υ pBar (fun lam ↦ ∏ i ∈ s, f i lam) := by
  classical
  exact (hgi₀.mul_constOneOrGrid hΥ hpBar
    (isConstOneOrGrid_prod hΥ hpBar (s.erase i₀) fun i hi ↦
      hf i (Finset.mem_of_mem_erase hi))).congr_eventuallyEq
    (Eventually.of_forall fun lam ↦ Finset.mul_prod_erase s (fun i ↦ f i lam) hi₀)

/-- Polynomial dependence of scaled Puiseux coefficients on finite jets: for every `q ∈ Υ` and
sufficiently high jet order `K`, `(deriv (fun Y ↦ F (Y, 0, 0)) 0) ^ N * gridCoeff ... q` is given
by a universal polynomial `P s : MvPolynomial (AuxJetIdx k K) ℝ` evaluated at
`auxJetExtract k K F`. -/
theorem exists_auxJetCoeffPoly {k : ℕ} (hk : 2 ≤ k)
    {xS : ℝ → Fin (k + 1) → ℝ} (hx : IsFullySyncBreaking xS)
    {Υ : Finset ℝ} (hΥ : IsClosedExponentGrid Υ (asynchronyOrder xS))
    (hw : ∀ i : Fin (k + 1), HasGridExpansion Υ (asynchronyOrder xS) (fun lam ↦ xS lam i))
    {K : ℕ} (hK1 : 1 ≤ K) {rMin : ℝ} (hrMin_pos : 0 < rMin)
    (hrMin_le : ∀ p ∈ Υ, rMin ≤ p) (hrMin_pBar : rMin ≤ asynchronyOrder xS)
    (hK_mul : asynchronyOrder xS + 1 ≤ ((K + 1 : ℕ) : ℝ) * rMin)
    {q : ℝ} (hqΥ : q ∈ Υ) :
    ∃ (N : ℕ) (P : Fin 2 → MvPolynomial (AuxJetIdx k K) ℝ),
      ∀ (F : ℝ × (EvenPerm (k + 1) → Fin k → ℝ) × ℝ → ℝ),
        IsAdmissibleAuxResponse k F → deriv (fun Y ↦ F (Y, 0, 0)) 0 ≠ 0 →
        ∀ s : Fin 2,
          (deriv (fun Y ↦ F (Y, 0, 0)) 0) ^ N *
            gridCoeff Υ (asynchronyOrder xS)
              (fun lam ↦ auxImplicitBranch (by omega) F xS lam s) q =
            MvPolynomial.eval (auxJetExtract k K F) (P s) := by
  classical
  let pBar := asynchronyOrder xS
  have hpBar : 0 < pBar := asynchronyOrder_pos (by omega) hx
  suffices hind : ∀ n : ℕ, ∀ q ∈ Υ, (Υ.filter (· < q)).card = n →
      ∃ (N : ℕ) (P : Fin 2 → MvPolynomial (AuxJetIdx k K) ℝ),
        ∀ (F : ℝ × (EvenPerm (k + 1) → Fin k → ℝ) × ℝ → ℝ),
          IsAdmissibleAuxResponse k F → deriv (fun Y ↦ F (Y, 0, 0)) 0 ≠ 0 →
          ∀ s : Fin 2,
            (deriv (fun Y ↦ F (Y, 0, 0)) 0) ^ N *
              gridCoeff Υ pBar (fun lam ↦ auxImplicitBranch (by omega) F xS lam s) q =
              MvPolynomial.eval (auxJetExtract k K F) (P s) from
    hind _ q hqΥ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro q hqΥ hcard
    have hq_le : q ≤ pBar := (hΥ.1 q hqΥ).2
    let S_lt : Finset ℝ := Υ.filter (· < q)
    have hcard_lt : ∀ p : S_lt, (Υ.filter (· < p.1)).card < n := fun ⟨p, hp⟩ ↦ by
      rcases Finset.mem_filter.mp hp with ⟨hpΥ, hpq⟩
      rw [← hcard]
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun r hr ↦ ?_, fun heq ↦ ?_⟩)
      · rcases Finset.mem_filter.mp hr with ⟨hrΥ, hrp⟩
        exact Finset.mem_filter.mpr ⟨hrΥ, hrp.trans hpq⟩
      · have hp_mem : p ∈ Υ.filter (· < q) := Finset.mem_filter.mpr ⟨hpΥ, hpq⟩
        rw [← heq] at hp_mem; exact lt_irrefl p (Finset.mem_filter.mp hp_mem).2
    choose N_sub P_sub h_sub using fun p : S_lt ↦
      ih _ (hcard_lt p) p.1 (Finset.mem_filter.mp p.2).1 rfl
    let M₀ : ℕ := (Finset.univ : Finset S_lt).sup N_sub
    let P_unif : S_lt → Fin 2 → MvPolynomial (AuxJetIdx k K) ℝ := fun p s ↦
      auxJetLinearPoly k K ^ (M₀ - N_sub p) * P_sub p s
    let X_s : Fin 2 → ℝ → EvenPerm (k + 1) → Fin k → ℝ := fun s ↦ sliceCoord (by omega) xS s
    let baseFun : ℕ → ℕ → SliceExpR k K → ∀ l : ℕ, (Fin l → S_lt) → Fin 2 → ℝ → ℝ :=
      fun _ m e l α s lam ↦
        if l = 0 ∧ m = 0 ∧ e = 0 then 0
        else (∏ u : EvenPerm (k + 1) × Fin k, (X_s s lam u.1 u.2) ^ (e u).1) *
          (∏ j : Fin l, lam ^ (α j).1) * lam ^ m
    have hbase_grid : ∀ m (e : SliceExpR k K) l (α : Fin l → S_lt) (s : Fin 2),
        HasGridExpansion Υ pBar (baseFun l m e l α s) := fun m e l α s ↦ by
      by_cases h000 : l = 0 ∧ m = 0 ∧ e = 0
      · simpa [baseFun, h000] using HasGridExpansion.zero hΥ.1
      · have hcond : ¬ (l = 0 ∧ m = 0 ∧ e = 0) := h000
        have hev : baseFun l m e l α s =
            fun lam ↦ (∏ u, (X_s s lam u.1 u.2) ^ (e u).1) *
              (∏ j : Fin l, lam ^ (α j).1) * lam ^ m := by
          ext lam; simp [baseFun, hcond]
        rw [hev]
        have hfX : ∀ u ∈ (Finset.univ : Finset (EvenPerm (k + 1) × Fin k)),
            IsConstOneOrGrid Υ pBar (fun lam ↦ (X_s s lam u.1 u.2) ^ (e u).1) := fun u _ ↦ by
          rcases Nat.eq_zero_or_pos (e u).1 with hz | hpos
          · exact Or.inl fun _ ↦ by simp [hz]
          · exact Or.inr ((hasGridExpansion_sliceCoord (by omega) hw s u.1 u.2).pow_succ
              hΥ hpBar hpos)
        have hPX_c : IsConstOneOrGrid Υ pBar
            (fun lam ↦ ∏ u, (X_s s lam u.1 u.2) ^ (e u).1) :=
          isConstOneOrGrid_prod hΥ hpBar Finset.univ hfX
        have hfY : ∀ j ∈ (Finset.univ : Finset (Fin l)),
            IsConstOneOrGrid Υ pBar (fun lam ↦ lam ^ (α j).1) := fun j _ ↦
          Or.inr (hasGridExpansion_rpow_mem hΥ.1 (Finset.mem_filter.mp (α j).2).1)
        have hPY_c : IsConstOneOrGrid Υ pBar (fun lam ↦ ∏ j : Fin l, lam ^ (α j).1) :=
          isConstOneOrGrid_prod hΥ hpBar Finset.univ hfY
        have hPlam_c : IsConstOneOrGrid Υ pBar (fun lam ↦ lam ^ m) := by
          rcases Nat.eq_zero_or_pos m with rfl | hm_pos
          · exact Or.inl fun _ ↦ by simp
          · exact Or.inr ((HasGridExpansion.id_lam hΥ).pow_succ hΥ hpBar hm_pos)
        rcases Nat.eq_zero_or_pos l with rfl | hl_pos
        · rcases Nat.eq_zero_or_pos m with rfl | hm_pos
          · have he_ne : e ≠ 0 := fun he0 ↦ hcond ⟨rfl, rfl, he0⟩
            have hex_u : ∃ u, 1 ≤ (e u).1 := by
              by_contra hall; push Not at hall
              exact he_ne (funext fun u ↦ Fin.ext (by
                simpa only [Pi.zero_apply, Fin.val_zero] using Nat.lt_one_iff.mp (hall u)))
            obtain ⟨u₀, hu₀⟩ := hex_u
            have hPX_g : HasGridExpansion Υ pBar (fun lam ↦ ∏ u, (X_s s lam u.1 u.2) ^ (e u).1) :=
              hasGridExpansion_prod_of_exists hΥ hpBar Finset.univ hfX (Finset.mem_univ u₀)
                ((hasGridExpansion_sliceCoord (by omega) hw s u₀.1 u₀.2).pow_succ hΥ hpBar hu₀)
            exact (hPX_g.mul_constOneOrGrid hΥ hpBar hPY_c).mul_constOneOrGrid hΥ hpBar hPlam_c
          · have hPlam_g : HasGridExpansion Υ pBar (fun lam ↦ lam ^ m) :=
              (HasGridExpansion.id_lam hΥ).pow_succ hΥ hpBar hm_pos
            exact ((hPlam_g.mul_constOneOrGrid hΥ hpBar hPX_c).mul_constOneOrGrid
              hΥ hpBar hPY_c).congr_eventuallyEq (Eventually.of_forall fun _ ↦ by ring)
        · have hPY_g : HasGridExpansion Υ pBar (fun lam ↦ ∏ j : Fin l, lam ^ (α j).1) :=
            hasGridExpansion_prod_of_exists hΥ hpBar Finset.univ hfY (Finset.mem_univ ⟨0, hl_pos⟩)
              (hasGridExpansion_rpow_mem hΥ.1 (Finset.mem_filter.mp (α ⟨0, hl_pos⟩).2).1)
          exact ((hPY_g.mul_constOneOrGrid hΥ hpBar hPX_c).mul_constOneOrGrid
            hΥ hpBar hPlam_c).congr_eventuallyEq (Eventually.of_forall fun _ ↦ by ring)
    let termPoly : ∀ l : ℕ, ℕ → SliceExpR k K → (Fin l → S_lt) → Fin 2 →
        MvPolynomial (AuxJetIdx k K) ℝ := fun l m e α s ↦
      -(auxJetSliceCoeffPoly k K l m (sliceExpFinsupp e) *
        auxJetLinearPoly k K ^ ((K - l) * M₀) * ∏ j : Fin l, P_unif (α j) s)
    let P_out : Fin 2 → MvPolynomial (AuxJetIdx k K) ℝ := fun s ↦
      ∑ l ∈ Finset.range (K + 1), ∑ m ∈ Finset.range (K + 1), ∑ e : SliceExpR k K,
        ∑ α : Fin l → S_lt, MvPolynomial.C (gridCoeff Υ pBar (baseFun l m e l α s) q) *
          termPoly l m e α s
    refine ⟨K * M₀ + 1, P_out, fun F hF ha s ↦ ?_⟩
    let J := auxJetExtract k K F
    let a := deriv (fun Y ↦ F (Y, 0, 0)) 0
    let y := fun lam ↦ auxImplicitBranch (by omega) F xS lam s
    have hy := hasGridExpansion_auxImplicitBranch hk hF ha hx hΥ hw s
    have ha_eval : MvPolynomial.eval J (auxJetLinearPoly k K) = a := by
      rw [eval_auxJetLinearPoly, auxJetLinearCoeff_extract hK1 hF]
    have h_unif_eval : ∀ p : S_lt,
        a ^ M₀ * gridCoeff Υ pBar y p.1 = MvPolynomial.eval J (P_unif p s) := fun p ↦ by
      have hle : N_sub p ≤ M₀ := Finset.le_sup (f := N_sub) (Finset.mem_univ p)
      dsimp [P_unif]
      rw [map_mul, map_pow, ha_eval, ← h_sub p F hF ha s, ← mul_assoc, ← pow_add,
        Nat.sub_add_cancel hle]
    let w₂ : ℝ → ℝ := fun lam ↦
      ∑ l ∈ Finset.range (K + 1), ∑ m ∈ Finset.range (K + 1), ∑ e : SliceExpR k K,
        ∑ α : Fin l → S_lt, MvPolynomial.eval J (termPoly l m e α s) * baseFun l m e l α s lam
    have hw₂_grid : HasGridExpansion Υ pBar w₂ :=
      hasGridExpansion_sum hΥ.1 (Finset.range (K + 1)) fun l _ ↦
        hasGridExpansion_sum hΥ.1 (Finset.range (K + 1)) fun m _ ↦
          hasGridExpansion_sum hΥ.1 Finset.univ fun e _ ↦
            hasGridExpansion_sum hΥ.1 Finset.univ fun α _ ↦ (hbase_grid m e l α s).const_mul _
    have hw₂_eq : ∀ lam, w₂ lam =
        -(∑ l ∈ Finset.range (K + 1), ∑ m ∈ Finset.range (K + 1),
          a ^ (K * M₀) * evalHalfPoly (auxJetSlicePoly k K J l m) (X_s s lam) *
            (truncLt Υ pBar y q lam) ^ l * lam ^ m) := fun lam ↦ by
      dsimp [w₂]; rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hlK : l ≤ K := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
      have hKM : K * M₀ = (K - l) * M₀ + l * M₀ := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hlK]
      have htrunc_scale : a ^ M₀ * truncLt Υ pBar y q lam =
          ∑ p : S_lt, MvPolynomial.eval J (P_unif p s) * lam ^ p.1 := by
        rw [truncLt_def, Finset.mul_sum, ← Finset.sum_attach S_lt]
        exact Finset.sum_congr rfl fun p _ ↦ by rw [← mul_assoc, h_unif_eval p]
      have hpow_l : a ^ (K * M₀) * (truncLt Υ pBar y q lam) ^ l =
          a ^ ((K - l) * M₀) * ∑ α : Fin l → S_lt,
            (∏ j : Fin l, MvPolynomial.eval J (P_unif (α j) s)) * (∏ j : Fin l, lam ^ (α j).1) := by
        have hlM : a ^ (K * M₀) * (truncLt Υ pBar y q lam) ^ l =
            a ^ ((K - l) * M₀) * (a ^ M₀ * truncLt Υ pBar y q lam) ^ l := by
          symm
          rw [mul_pow, ← pow_mul, mul_comm M₀ l, ← mul_assoc, ← pow_add, ← hKM]
        rw [hlM, htrunc_scale, sum_pow_eq_sum_pi]
        congr 1; exact Finset.sum_congr rfl fun α _ ↦ Finset.prod_mul_distrib
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [evalHalfPoly_auxJetSlicePoly_eq_sum,
        show a ^ (K * M₀) * (∑ e : SliceExpR k K,
            MvPolynomial.eval J (auxJetSliceCoeffPoly k K l m (sliceExpFinsupp e)) *
              ∏ u, (X_s s lam u.1 u.2) ^ (e u).1) * (truncLt Υ pBar y q lam) ^ l * lam ^ m =
          (∑ e : SliceExpR k K,
            MvPolynomial.eval J (auxJetSliceCoeffPoly k K l m (sliceExpFinsupp e)) *
              ∏ u, (X_s s lam u.1 u.2) ^ (e u).1) *
            (a ^ (K * M₀) * (truncLt Υ pBar y q lam) ^ l) * lam ^ m by ring,
        hpow_l, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      by_cases h000 : l = 0 ∧ m = 0 ∧ e = 0
      · rcases h000 with ⟨rfl, rfl, rfl⟩
        have he0 : sliceExpFinsupp (0 : SliceExpR k K) = 0 := by ext u; simp [sliceExpFinsupp]
        simp [baseFun, termPoly, he0, auxJetSliceCoeffPoly_zero_zero_zero]
      · simp only [baseFun, h000, ↓reduceIte, termPoly, map_neg, map_mul, map_pow, map_prod,
          ha_eval]
        ring
    let r : ℝ := min (pBar + 1) (q + rMin)
    have hqr : q < r := lt_min (by linarith) (by linarith)
    have heq_O := (auxBranch_eq_isBigO hk hF ha hx hΥ hw hrMin_pos hrMin_le hrMin_pBar hK_mul
      s).trans (isBigO_rpow_ge (min_le_left (pBar + 1) (q + rMin)))
    have hrep_O := (truncReplacement_isBigO hk hx hΥ hw hrMin_pos hrMin_le hrMin_pBar hy
      (constantCoeff_auxJetSlicePoly_one_zero k K J) K s hq_le).trans
      (isBigO_rpow_ge (min_le_right (pBar + 1) (q + rMin)))
    have hdiff_O : (fun lam ↦ a ^ (K * M₀ + 1) * y lam - w₂ lam) =O[𝓝[>] 0]
        (fun lam ↦ lam ^ r) := by
      refine (((heq_O.sub hrep_O).const_mul_left (a ^ (K * M₀)))).congr_left fun lam ↦ ?_
      have hscale_sum : (∑ l ∈ Finset.range (K + 1), ∑ m ∈ Finset.range (K + 1),
          a ^ (K * M₀) * evalHalfPoly (auxJetSlicePoly k K J l m) (X_s s lam) *
            (truncLt Υ pBar y q lam) ^ l * lam ^ m) =
          a ^ (K * M₀) * ∑ l ∈ Finset.range (K + 1), ∑ m ∈ Finset.range (K + 1),
            evalHalfPoly (auxJetSlicePoly k K J l m) (X_s s lam) *
              (truncLt Υ pBar y q lam) ^ l * lam ^ m := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ ↦ by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun m _ ↦ by ring
      rw [hw₂_eq lam, hscale_sum, _root_.pow_succ]
      dsimp only [J, a, y, pBar, X_s]
      ring
    have hw₁_grid : HasGridExpansion Υ pBar (fun lam ↦ a ^ (K * M₀ + 1) * y lam) :=
      hy.const_mul _
    have hgc_eq := gridCoeff_eq_of_sub_isBigO_gt hw₁_grid hw₂_grid hq_le hqr hdiff_O q hqΥ le_rfl
    rw [gridCoeff_const_mul] at hgc_eq
    rw [hgc_eq]
    dsimp [w₂, P_out]
    rw [gridCoeff_sum hΥ.1 _ (fun l _ ↦ hasGridExpansion_sum hΥ.1 _ fun m _ ↦
      hasGridExpansion_sum hΥ.1 _ fun e _ ↦
        hasGridExpansion_sum hΥ.1 _ fun α _ ↦ (hbase_grid m e l α s).const_mul _), map_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [gridCoeff_sum hΥ.1 _ (fun m _ ↦ hasGridExpansion_sum hΥ.1 _ fun e _ ↦
      hasGridExpansion_sum hΥ.1 _ fun α _ ↦ (hbase_grid m e l α s).const_mul _), map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [gridCoeff_sum hΥ.1 _ (fun e _ ↦
      hasGridExpansion_sum hΥ.1 _ fun α _ ↦ (hbase_grid m e l α s).const_mul _), map_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [gridCoeff_sum hΥ.1 _ (fun α _ ↦ (hbase_grid m e l α s).const_mul _), map_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [gridCoeff_const_mul, map_mul, MvPolynomial.eval_C, mul_comm]

private lemma tendsto_sliceCoord_zero {k : ℕ} (hk : 1 ≤ k)
    {xS : ℝ → Fin (k + 1) → ℝ} (hx0 : Tendsto xS (𝓝[>] (0 : ℝ)) (𝓝 0)) (t : Fin 2) :
    Tendsto (sliceCoord hk xS t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  refine tendsto_pi_nhds.mpr fun σ ↦ tendsto_pi_nhds.mpr fun r ↦ ?_
  rcases fin2_eq_zero_or_one t with rfl | rfl
  · simpa [sliceCoord_zero] using (tendsto_pi_nhds.mp hx0) (σ.1 r.succ)
  · simpa only [sliceCoord_one, Function.comp_apply, oddSlice_apply, permSlice_apply,
      Pi.zero_apply] using (tendsto_pi_nhds.mp hx0) ((oddPermEquiv hk σ).1 r.succ)

private lemma explicit_auxImplicitBranch_of_neg_id_add {k : ℕ} (hk : 1 ≤ k)
    {H : (EvenPerm (k + 1) → Fin k → ℝ) × ℝ → ℝ}
    (hH0 : H (0, 0) = 0) (hH_cd : ContDiff ℝ ∞ H)
    (hH_sym : ∀ lam, IsHalfPermInvariant (fun X ↦ H (X, lam)))
    {xS : ℝ → Fin (k + 1) → ℝ} (hx0 : Tendsto xS (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    let F : ℝ × (EvenPerm (k + 1) → Fin k → ℝ) × ℝ → ℝ := fun p ↦ -p.1 + H p.2
    IsAdmissibleAuxResponse k F ∧
      deriv (fun Y ↦ F (Y, 0, 0)) 0 = -1 ∧
      ∀ s : Fin 2, (fun lam ↦ auxImplicitBranch hk F xS lam s) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun lam ↦ H (sliceCoord hk xS s lam, lam)) := by
  intro F
  have hF_adm : IsAdmissibleAuxResponse k F := by
    rw [isAdmissibleAuxResponse_iff]
    refine ⟨contDiff_fst.neg.add (hH_cd.comp contDiff_snd), by simp [F, hH0], fun y lam ↦ ?_⟩
    rw [isHalfPermInvariant_iff]; intro π X
    dsimp [F]; rw [isHalfPermInvariant_iff.mp (hH_sym lam) π X]
  have ha : deriv (fun Y ↦ F (Y, 0, 0)) 0 = -1 := by
    have hd : HasDerivAt (fun Y : ℝ ↦ -Y + H (0, 0)) (-1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).neg.add_const (H (0, 0))
    exact hd.deriv
  refine ⟨hF_adm, ha, fun s ↦ ?_⟩
  let y : ℝ → Fin 2 → ℝ := fun lam t ↦ H (sliceCoord hk xS t lam, lam)
  have hy0 : Tendsto y (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun t ↦ ?_
    have hlam0 : Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have hpair : Tendsto (fun lam ↦ (sliceCoord hk xS t lam, lam)) (𝓝[>] 0) (𝓝 (0, 0)) :=
      (tendsto_sliceCoord_zero hk hx0 t).prodMk_nhds hlam0
    have hcomp := (hH_cd.continuous.tendsto (0, 0)).comp hpair
    rwa [hH0] at hcomp
  have hsol : ∀ᶠ lam in 𝓝[>] (0 : ℝ),
      F (y lam 0, evenSlice (xS lam), lam) = 0 ∧
        evalOdd hk (fun X ↦ F (y lam 1, X, lam)) (oddSlice (xS lam)) = 0 :=
    Eventually.of_forall fun lam ↦ by
      refine ⟨?_, ?_⟩
      · simp only [F, y, sliceCoord_zero]; ring
      · rw [evalOdd_def]; simp only [F, y, sliceCoord_one]; ring
  have heq := eventually_eq_auxImplicitBranch_of_eq_zero hk hF_adm (by linarith [ha]) hx0 hy0 hsol
  exact heq.symm.mono fun lam hlam ↦ congrFun hlam s

/-- **Open-dense jet genericity for reluctant synchrony breaking**: for any fully
synchrony-breaking Puiseux core branch `xS` (`2 ≤ k`), there exist a jet order `K : ℕ` (`1 ≤ K`)
and an open dense subset `U ⊆ AuxJetSpace k K` such that every admissible auxiliary response `F`
with `auxJetExtract k K F ∈ U` satisfies `deriv (fun Y ↦ F (Y, 0, 0)) 0 ≠ 0`,
`y_s(lam) ~ lam ^ genericComponentOrder xS` (`s = 0, 1`), and
`y_0(lam) - y_1(lam) ~ lam ^ asynchronyOrder xS`. -/
theorem exists_open_dense_auxJet_reluctant {k : ℕ} (hk : 2 ≤ k)
    {xS : ℝ → Fin (k + 1) → ℝ} (hx : IsFullySyncBreaking xS) (hA : HasPuiseuxAnsatz xS) :
    ∃ (K : ℕ) (U : Set (AuxJetSpace k K)),
      1 ≤ K ∧ IsOpen U ∧ Dense U ∧
      ∀ (F : ℝ × (EvenPerm (k + 1) → Fin k → ℝ) × ℝ → ℝ),
        IsAdmissibleAuxResponse k F → auxJetExtract k K F ∈ U →
        deriv (fun Y ↦ F (Y, 0, 0)) 0 ≠ 0 ∧
        HasAsymptoticPower (fun lam ↦ auxImplicitBranch (by omega) F xS lam 0)
          (genericComponentOrder xS) ∧
        HasAsymptoticPower (fun lam ↦ auxImplicitBranch (by omega) F xS lam 1)
          (genericComponentOrder xS) ∧
        HasAsymptoticPower
          (fun lam ↦ auxImplicitBranch (by omega) F xS lam 0 -
            auxImplicitBranch (by omega) F xS lam 1)
          (asynchronyOrder xS) := by
  classical
  obtain ⟨Υ, hΥ, hw⟩ := HasPuiseuxAnsatz.exists_closedExponentGrid (by omega) hx hA
  let pBar := asynchronyOrder xS
  let pTilde := genericComponentOrder xS
  have hpBar_mem : pBar ∈ Υ := asynchronyOrder_mem_of_isClosedExponentGrid (by omega) hx hΥ hw
  have hpTilde_mem : pTilde ∈ Υ := genericComponentOrder_mem_closedGrid hk hx hΥ hw
  have hpTilde_lt : pTilde < pBar := genericComponentOrder_lt_asynchronyOrder (by omega) hx hA
  have hx0 : Tendsto xS (𝓝[>] 0) (𝓝 0) := HasPuiseuxAnsatz.tendsto_zero (by omega) hx hA
  obtain ⟨rMin, K, hrMin_pos, hrMin_le, hrMin_pBar, hKM, hK_mul⟩ :=
    exists_closedGrid_rMin_and_jetOrder (by omega) hx hΥ hw (max 2 (k * (k + 1) / 2))
  have hK1 : 1 ≤ K := le_trans (by omega : 1 ≤ 2) ((le_max_left _ _).trans hKM)
  obtain ⟨N_bar, P_bar, hP_bar⟩ :=
    exists_auxJetCoeffPoly hk hx hΥ hw hK1 hrMin_pos hrMin_le hrMin_pBar hK_mul hpBar_mem
  obtain ⟨N_til, P_til, hP_til⟩ :=
    exists_auxJetCoeffPoly hk hx hΥ hw hK1 hrMin_pos hrMin_le hrMin_pBar hK_mul hpTilde_mem
  have hex_stair : ∃ J₀ : AuxJetSpace k K,
      MvPolynomial.eval J₀ (auxJetLinearPoly k K) ≠ 0 ∧
        MvPolynomial.eval J₀ (P_bar 0 - P_bar 1) ≠ 0 := by
    let H_st : (EvenPerm (k + 1) → Fin k → ℝ) × ℝ → ℝ := fun w ↦ staircaseFun k w.1
    have hH0 : H_st (0, 0) = 0 := by
      simp only [H_st, staircaseFun_def]
      exact Finset.sum_eq_zero fun σ _ ↦
        Finset.prod_eq_zero (Finset.mem_univ (⟨0, by omega⟩ : Fin k)) (by simp)
    have hH_cd : ContDiff ℝ ∞ H_st := by
      dsimp [H_st]; simp_rw [staircaseFun_def]; fun_prop
    have hH_sym : ∀ lam, IsHalfPermInvariant (fun X ↦ H_st (X, lam)) :=
      fun _ ↦ isHalfPermInvariant_staircaseFun k
    obtain ⟨hF_adm, ha, hy_eq⟩ :=
      explicit_auxImplicitBranch_of_neg_id_add (by omega) hH0 hH_cd hH_sym hx0
    have ha_ne : deriv (fun Y ↦ (-Y + H_st (0, 0))) 0 ≠ 0 := by linarith [ha]
    let F_st : ℝ × (EvenPerm (k + 1) → Fin k → ℝ) × ℝ → ℝ := fun p ↦ -p.1 + H_st p.2
    let y₀ := fun lam ↦ auxImplicitBranch (by omega) F_st xS lam 0
    let y₁ := fun lam ↦ auxImplicitBranch (by omega) F_st xS lam 1
    have hy₀_g := hasGridExpansion_auxImplicitBranch hk hF_adm ha_ne hx hΥ hw 0
    have hy₁_g := hasGridExpansion_auxImplicitBranch hk hF_adm ha_ne hx hΥ hw 1
    have hdiff_ev : (fun lam ↦ y₀ lam - y₁ lam) =ᶠ[𝓝[>] 0]
        (fun lam ↦ ∏ i : Fin (k + 1), ∏ j ∈ Finset.Iio i, (xS lam i - xS lam j)) := by
      filter_upwards [hy_eq 0, hy_eq 1] with lam h0 h1
      simp only [H_st, sliceCoord_zero] at h0
      simp only [H_st, sliceCoord_one] at h1
      dsimp [y₀, y₁]
      rw [h0, h1, ← evalOdd_def (by omega) (staircaseFun k) (oddSlice (xS lam)),
        staircaseFun_evenSlice_sub_oddSlice (by omega)]
    have hpow_diff : HasAsymptoticPower (fun lam ↦ y₀ lam - y₁ lam) pBar :=
      (hasAsymptoticPower_vandermondeProd hx).congr_eventuallyEq hdiff_ev.symm
    have hc_ne := (mem_and_gridCoeff_ne_of_hasAsymptoticPower (hy₀_g.sub hy₁_g)
      hpow_diff le_rfl).2
    refine ⟨auxJetExtract k K F_st, ?_, ?_⟩
    · rw [eval_auxJetLinearPoly, auxJetLinearCoeff_extract hK1 hF_adm]; exact ha_ne
    · rw [map_sub, ← hP_bar F_st hF_adm ha_ne 0, ← hP_bar F_st hF_adm ha_ne 1,
        ← mul_sub, ← gridCoeff_sub hy₀_g hy₁_g]
      exact mul_ne_zero (pow_ne_zero N_bar ha_ne) hc_ne
  have hex_comp : ∀ s : Fin 2, ∃ J_s : AuxJetSpace k K, MvPolynomial.eval J_s (P_til s) ≠ 0 := by
    intro s
    have hwitness : ∃ H : (EvenPerm (k + 1) → Fin k → ℝ) × ℝ → ℝ,
        H (0, 0) = 0 ∧ ContDiff ℝ ∞ H ∧ (∀ lam, IsHalfPermInvariant (fun X ↦ H (X, lam))) ∧
          HasAsymptoticPower (fun lam ↦ H (sliceCoord (by omega) xS s lam, lam)) pTilde := by
      have hcases : pTilde = 1 ∨ pTilde = 2 * minCompOrder xS ∨
          ∃ hex : (∃ r > (0 : ℝ), HasAsymptoticPower (fun lam ↦ ∑ i, xS lam i) r),
            pTilde = Classical.choose hex := by
        dsimp [pTilde]; rw [genericComponentOrder_def]
        split_ifs with hex
        · rcases le_total (Classical.choose hex) (min (2 * minCompOrder xS) 1) with h1 | h2
          · exact Or.inr (Or.inr ⟨hex, min_eq_left h1⟩)
          · rw [min_eq_right h2]
            rcases le_total (2 * minCompOrder xS) 1 with h3 | h4
            · exact Or.inr (Or.inl (min_eq_left h3))
            · exact Or.inl (min_eq_right h4)
        · rcases le_total (2 * minCompOrder xS) 1 with h3 | h4
          · exact Or.inr (Or.inl (min_eq_left h3))
          · exact Or.inl (min_eq_right h4)
      let r₀ : Fin k := ⟨0, by omega⟩
      have hfac_ne : ((k.factorial / 2 : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (factorial_div_two_pos hk).ne'
      rcases hcases with hp1 | hp2 | ⟨hex, hps⟩
      · refine ⟨fun w ↦ w.2, rfl, contDiff_snd, fun _ ↦ by rw [isHalfPermInvariant_iff]; simp, ?_⟩
        rw [hp1]
        exact (hasAsymptoticPower_const_mul_rpow one_ne_zero 1).congr_eventuallyEq
          (eventually_pos_nhdsGT.mono fun lam _ ↦ by simp)
      · refine ⟨fun w ↦ ∑ σ : EvenPerm (k + 1), (w.1 σ r₀) ^ 2, by simp, by fun_prop,
          fun _ ↦ isHalfPermInvariant_iff.mpr fun π X ↦
            Equiv.sum_comp π fun σ ↦ (X σ r₀) ^ 2, ?_⟩
        obtain ⟨_, ⟨i₀, hc_i₀⟩, _, hx_o, _⟩ := minCompOrder_grid_props hk hx hΥ hw
        let s₀ := minCompOrder xS
        let c : Fin (k + 1) → ℝ := fun i ↦ gridCoeff Υ pBar (fun lam ↦ xS lam i) s₀
        have htend_i : ∀ i : Fin (k + 1),
            Tendsto (fun lam ↦ xS lam i / lam ^ s₀) (𝓝[>] 0) (𝓝 (c i)) := fun i ↦ by
          have h0 : Tendsto (fun lam ↦ (xS lam i - c i * lam ^ s₀) / lam ^ s₀) (𝓝[>] 0) (𝓝 0) :=
            (hx_o i).tendsto_div_nhds_zero
          have heq : (fun lam : ℝ ↦ (xS lam i - c i * lam ^ s₀) / lam ^ s₀ + c i) =ᶠ[𝓝[>] 0]
              (fun lam ↦ xS lam i / lam ^ s₀) :=
            eventually_pos_nhdsGT.mono fun lam hlam ↦ by
              have hne : lam ^ s₀ ≠ 0 := (Real.rpow_pos_of_pos hlam s₀).ne'
              dsimp only; rw [sub_div, mul_div_cancel_right₀ _ hne, sub_add_cancel]
          simpa using (h0.add tendsto_const_nhds).congr' heq
        have hsum_sq_pos : 0 < ∑ i : Fin (k + 1), (c i) ^ 2 :=
          lt_of_lt_of_le (sq_pos_of_ne_zero hc_i₀)
            (Finset.single_le_sum (f := fun i ↦ (c i) ^ 2) (fun _ _ ↦ sq_nonneg _)
              (Finset.mem_univ i₀))
        have hpow_sq : HasAsymptoticPower (fun lam ↦ ∑ i : Fin (k + 1), (xS lam i) ^ 2)
            (2 * s₀) := by
          refine hasAsymptoticPower_iff_tendsto_div.mpr ⟨∑ i, (c i) ^ 2, hsum_sq_pos.ne', ?_⟩
          have ht_sum : Tendsto (fun lam ↦ ∑ i : Fin (k + 1), (xS lam i / lam ^ s₀) ^ 2)
              (𝓝[>] 0) (𝓝 (∑ i, (c i) ^ 2)) := by
            suffices ∀ S : Finset (Fin (k + 1)),
                Tendsto (fun lam ↦ ∑ i ∈ S, (xS lam i / lam ^ s₀) ^ 2)
                  (𝓝[>] 0) (𝓝 (∑ i ∈ S, (c i) ^ 2)) from this Finset.univ
            intro S; induction S using Finset.cons_induction with
            | empty => simp
            | cons j t _ ih => simpa only [Finset.sum_cons] using ((htend_i j).pow 2).add ih
          refine ht_sum.congr' (eventually_pos_nhdsGT.mono fun lam hlam ↦ ?_)
          dsimp only; rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [div_pow, ← Real.rpow_natCast (lam ^ s₀) 2, ← Real.rpow_mul hlam.le, mul_comm]
          norm_num
        have horbit : ∀ lam, ∑ σ : EvenPerm (k + 1), (sliceCoord (by omega) xS s lam σ r₀) ^ 2 =
            ((k.factorial / 2 : ℕ) : ℝ) * ∑ i : Fin (k + 1), (xS lam i) ^ 2 := fun lam ↦ by
          rcases fin2_eq_zero_or_one s with rfl | rfl
          · rw [sliceCoord_zero]; exact sum_evenSlice_apply hk r₀ (xS lam) (· ^ 2)
          · simp only [sliceCoord_one, Function.comp_apply]
            rw [Equiv.sum_comp (oddPermEquiv (by omega)) fun τ ↦ (oddSlice (xS lam) τ r₀) ^ 2]
            exact sum_oddSlice_apply hk r₀ (xS lam) (· ^ 2)
        rw [hp2]
        exact (hpow_sq.const_mul hfac_ne).congr_eventuallyEq
          (Eventually.of_forall fun lam ↦ (horbit lam).symm)
      · refine ⟨fun w ↦ ∑ σ : EvenPerm (k + 1), w.1 σ r₀, by simp, by fun_prop,
          fun _ ↦ isHalfPermInvariant_iff.mpr fun π X ↦ Equiv.sum_comp π fun σ ↦ X σ r₀, ?_⟩
        have horbit : ∀ lam, ∑ σ : EvenPerm (k + 1), sliceCoord (by omega) xS s lam σ r₀ =
            ((k.factorial / 2 : ℕ) : ℝ) * ∑ i : Fin (k + 1), xS lam i := fun lam ↦ by
          rcases fin2_eq_zero_or_one s with rfl | rfl
          · rw [sliceCoord_zero]; exact sum_evenSlice_apply hk r₀ (xS lam) id
          · simp only [sliceCoord_one, Function.comp_apply]
            rw [Equiv.sum_comp (oddPermEquiv (by omega)) fun τ ↦ oddSlice (xS lam) τ r₀]
            exact sum_oddSlice_apply hk r₀ (xS lam) id
        rw [hps]
        exact ((Classical.choose_spec hex).2.const_mul hfac_ne).congr_eventuallyEq
          (Eventually.of_forall fun lam ↦ (horbit lam).symm)
    obtain ⟨H, hH0, hH_cd, hH_sym, hpow_H⟩ := hwitness
    obtain ⟨hF_adm, ha, hy_eq⟩ :=
      explicit_auxImplicitBranch_of_neg_id_add (by omega) hH0 hH_cd hH_sym hx0
    have ha_ne : deriv (fun Y ↦ (-Y + H (0, 0))) 0 ≠ 0 := by linarith [ha]
    let F_w : ℝ × (EvenPerm (k + 1) → Fin k → ℝ) × ℝ → ℝ := fun p ↦ -p.1 + H p.2
    have hy_g := hasGridExpansion_auxImplicitBranch hk hF_adm ha_ne hx hΥ hw s
    have hpow_y := hpow_H.congr_eventuallyEq (hy_eq s).symm
    have hc_ne := (mem_and_gridCoeff_ne_of_hasAsymptoticPower hy_g hpow_y hpTilde_lt.le).2
    refine ⟨auxJetExtract k K F_w, ?_⟩
    rw [← hP_til F_w hF_adm ha_ne s]
    exact mul_ne_zero (pow_ne_zero N_til ha_ne) hc_ne
  obtain ⟨J₀, hJ₀_lin, hJ₀_diff⟩ := hex_stair
  obtain ⟨J_c0, hJc0⟩ := hex_comp 0
  obtain ⟨J_c1, hJc1⟩ := hex_comp 1
  let U_lin : Set (AuxJetSpace k K) := {J | MvPolynomial.eval J (auxJetLinearPoly k K) ≠ 0}
  let U_diff : Set (AuxJetSpace k K) := {J | MvPolynomial.eval J (P_bar 0 - P_bar 1) ≠ 0}
  let U_c0 : Set (AuxJetSpace k K) := {J | MvPolynomial.eval J (P_til 0) ≠ 0}
  let U_c1 : Set (AuxJetSpace k K) := {J | MvPolynomial.eval J (P_til 1) ≠ 0}
  let U : Set (AuxJetSpace k K) := U_lin ∩ U_diff ∩ U_c0 ∩ U_c1
  have hU_open : IsOpen U :=
    (((isOpen_mvPoly_eval_ne_zero _).inter (isOpen_mvPoly_eval_ne_zero _)).inter
      (isOpen_mvPoly_eval_ne_zero _)).inter (isOpen_mvPoly_eval_ne_zero _)
  have hd_lin : Dense U_lin := dense_mvPoly_eval_ne_zero ⟨J₀, hJ₀_lin⟩
  have hd_diff : Dense U_diff := dense_mvPoly_eval_ne_zero ⟨J₀, hJ₀_diff⟩
  have hd_c0 : Dense U_c0 := dense_mvPoly_eval_ne_zero ⟨J_c0, hJc0⟩
  have hd_c1 : Dense U_c1 := dense_mvPoly_eval_ne_zero ⟨J_c1, hJc1⟩
  have hd12 : Dense (U_lin ∩ U_diff) :=
    hd_lin.inter_of_isOpen_left hd_diff (isOpen_mvPoly_eval_ne_zero _)
  have hd123 : Dense (U_lin ∩ U_diff ∩ U_c0) :=
    hd12.inter_of_isOpen_left hd_c0
      ((isOpen_mvPoly_eval_ne_zero _).inter (isOpen_mvPoly_eval_ne_zero _))
  have hU_dense : Dense U :=
    hd123.inter_of_isOpen_left hd_c1
      (((isOpen_mvPoly_eval_ne_zero _).inter (isOpen_mvPoly_eval_ne_zero _)).inter
        (isOpen_mvPoly_eval_ne_zero _))
  refine ⟨K, U, hK1, hU_open, hU_dense, fun F hF hJ ↦ ?_⟩
  rcases hJ with ⟨⟨⟨hlin, hdiff⟩, hc0⟩, hc1⟩
  have ha : deriv (fun Y ↦ F (Y, 0, 0)) 0 ≠ 0 := by
    rwa [← auxJetLinearCoeff_extract hK1 hF, ← eval_auxJetLinearPoly]
  have hy_pow : ∀ s : Fin 2,
      HasAsymptoticPower (fun lam ↦ auxImplicitBranch (by omega) F xS lam s) pTilde := fun s ↦ by
    let y_s := fun lam ↦ auxImplicitBranch (by omega) F xS lam s
    have hy_g := hasGridExpansion_auxImplicitBranch hk hF ha hx hΥ hw s
    have hzero_lt := (gridCoeff_auxImplicitBranch_eq_zero_of_lt_genericComponentOrder
      hk hF ha hx hΥ hw s).1
    have hP_ne : MvPolynomial.eval (auxJetExtract k K F) (P_til s) ≠ 0 := by
      rcases fin2_eq_zero_or_one s with rfl | rfl
      · exact hc0
      · exact hc1
    have hc_ne : gridCoeff Υ pBar y_s pTilde ≠ 0 := fun hz ↦ hP_ne <| by
      rw [← hP_til F hF ha s, hz, mul_zero]
    have hp_supp : pTilde ∈ gridSupport Υ pBar y_s := mem_gridSupport_iff.mpr ⟨hpTilde_mem, hc_ne⟩
    have hmin_eq : (gridSupport Υ pBar y_s).min' ⟨pTilde, hp_supp⟩ = pTilde := by
      refine le_antisymm (Finset.min'_le _ pTilde hp_supp) ?_
      by_contra hlt
      rcases mem_gridSupport_iff.mp (Finset.min'_mem _ ⟨pTilde, hp_supp⟩) with ⟨hmΥ, hm_ne⟩
      exact hm_ne (hzero_lt _ hmΥ (lt_of_not_ge hlt))
    rw [← hmin_eq]; exact hy_g.hasAsymptoticPower_of_nonempty_supp ⟨pTilde, hp_supp⟩
  have hdiff_pow : HasAsymptoticPower
      (fun lam ↦ auxImplicitBranch (by omega) F xS lam 0 -
        auxImplicitBranch (by omega) F xS lam 1) pBar := by
    let y₀ := fun lam ↦ auxImplicitBranch (by omega) F xS lam 0
    let y₁ := fun lam ↦ auxImplicitBranch (by omega) F xS lam 1
    have hy₀_g := hasGridExpansion_auxImplicitBranch hk hF ha hx hΥ hw 0
    have hy₁_g := hasGridExpansion_auxImplicitBranch hk hF ha hx hΥ hw 1
    have hd_g := hy₀_g.sub hy₁_g
    have heq_lt := (truncLe_auxImplicitBranch_eq_of_lt hk hF ha hx hΥ hw).1
    have hc_ne : gridCoeff Υ pBar (fun lam ↦ y₀ lam - y₁ lam) pBar ≠ 0 := fun hz ↦ hdiff <| by
      rw [map_sub, ← hP_bar F hF ha 0, ← hP_bar F hF ha 1, ← mul_sub, ← gridCoeff_sub hy₀_g hy₁_g,
        hz, mul_zero]
    have hp_supp : pBar ∈ gridSupport Υ pBar (fun lam ↦ y₀ lam - y₁ lam) :=
      mem_gridSupport_iff.mpr ⟨hpBar_mem, hc_ne⟩
    have hmin_eq : (gridSupport Υ pBar (fun lam ↦ y₀ lam - y₁ lam)).min' ⟨pBar, hp_supp⟩ =
        pBar := by
      refine le_antisymm (Finset.min'_le _ pBar hp_supp) ?_
      by_contra hlt
      rcases mem_gridSupport_iff.mp (Finset.min'_mem _ ⟨pBar, hp_supp⟩) with ⟨hmΥ, hm_ne⟩
      rw [gridCoeff_sub hy₀_g hy₁_g, heq_lt _ hmΥ (lt_of_not_ge hlt), sub_self] at hm_ne
      exact hm_ne rfl
    rw [← hmin_eq]; exact hd_g.hasAsymptoticPower_of_nonempty_supp ⟨pBar, hp_supp⟩
  exact ⟨ha, hy_pow 0, hy_pow 1, hdiff_pow⟩

end JetGenericity

/-! ### 2. Partial-Core and Full-Core Reluctant Bifurcation Theorems (Theorem 4.2 & Remark 5) -/

section MainBifurcationTheorems

private lemma tendsto_vertical_deriv_auxImplicitBranch {k : ℕ} (hk : 1 ≤ k)
    {F : ℝ × (EvenPerm (k + 1) → Fin k → ℝ) × ℝ → ℝ}
    (hF : IsAdmissibleAuxResponse k F) (ha : deriv (fun Y ↦ F (Y, 0, 0)) 0 ≠ 0)
    {xS : ℝ → Fin (k + 1) → ℝ} (hx0 : Tendsto xS (𝓝[>] (0 : ℝ)) (𝓝 0)) (s : Fin 2) :
    Tendsto
      (fun lam ↦ deriv (fun u ↦ F (u, sliceCoord hk xS s lam, lam))
        (auxImplicitBranch hk F xS lam s))
      (𝓝[>] (0 : ℝ)) (𝓝 (deriv (fun Y ↦ F (Y, 0, 0)) 0)) := by
  let W := (EvenPerm (k + 1) → Fin k → ℝ) × ℝ
  have hF_sm : ContDiff ℝ ∞ F := (isAdmissibleAuxResponse_iff.mp hF).1
  have hF_c1 : ContDiff ℝ 1 F := hF_sm.of_le (by decide)
  have hpart : ∀ q : ℝ × W,
      deriv (fun u : ℝ ↦ F (u, q.2)) q.1 = fderiv ℝ F q (1, 0) := fun q ↦ by
    have hfd := (hF_c1.differentiable one_ne_zero).differentiableAt (x := q) |>.hasFDerivAt
    exact (hfd.comp_hasDerivAt q.1
      ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))).deriv
  have hcont : Continuous (fun q : ℝ × W ↦ fderiv ℝ F q (1, 0)) :=
    (hF_c1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hy_lim : Tendsto (fun lam ↦ auxImplicitBranch hk F xS lam s) (𝓝[>] 0) (𝓝 0) :=
    tendsto_pi_nhds.mp (tendsto_auxImplicitBranch_zero hk hF ha hx0) s
  have hX_lim : Tendsto (sliceCoord hk xS s) (𝓝[>] 0) (𝓝 0) :=
    tendsto_sliceCoord_zero hk hx0 s
  have hlam_lim : Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hq_lim : Tendsto (fun lam ↦ (auxImplicitBranch hk F xS lam s,
      (sliceCoord hk xS s lam, lam))) (𝓝[>] 0) (𝓝 (0, (0, 0))) :=
    hy_lim.prodMk_nhds (hX_lim.prodMk_nhds hlam_lim)
  have hlim := (hcont.tendsto (0, (0, 0))).comp hq_lim
  rw [← hpart (0, (0, 0))] at hlim
  exact hlim.congr fun lam ↦ (hpart (auxImplicitBranch hk F xS lam s,
    (sliceCoord hk xS s lam, lam))).symm

/-- **Exact local asymptotic stability equivalence along `auxImplicitBranch`**: for any finite
hypernetwork `N`, smooth parametric core response `G`, admissible auxiliary response `F` with
`deriv (fun Y ↦ F (Y, 0, 0)) 0 ≠ 0`, and core curve `x : ℝ → V → ℝ` whose selected coordinates
`fun i ↦ x lam (ι i)` tend to `0` as `lam → 0⁺`, eventually in `𝓝[>] 0` the augmented state
`Sum.elim (x lam) (auxImplicitBranch hk F (fun t i ↦ x t (ι i)) lam)` is locally asymptotically
stable for `augParamScalarField N hk ι G F` if and only if `x lam` is locally asymptotically stable
for `N.paramScalarField G` and `deriv (fun Y ↦ F (Y, 0, 0)) 0 < 0`. -/
theorem eventually_isAsympStable_augParamScalarField_iff
    {V H : Type*} [Fintype V] [Fintype H] (N : Hypernetwork V H)
    {k : ℕ} (hk : 1 ≤ k) (ι : Fin (k + 1) → V)
    {G : N.ScalarParamResponseFamily} (hG : N.IsSmoothParamScalarResponse G)
    {F : ℝ × (EvenPerm (k + 1) → Fin k → ℝ) × ℝ → ℝ}
    (hF : IsAdmissibleAuxResponse k F) (ha : deriv (fun Y ↦ F (Y, 0, 0)) 0 ≠ 0)
    {x : ℝ → V → ℝ} (hx0 : Tendsto (fun lam i ↦ x lam (ι i)) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    let y := auxImplicitBranch hk F (fun lam i ↦ x lam (ι i))
    ∀ᶠ lam in 𝓝[>] (0 : ℝ),
      ODE.IsAsympStableEquilibrium
        (fun w ↦ augParamScalarField N hk ι G F w lam) (Sum.elim (x lam) (y lam)) ↔
      (ODE.IsAsympStableEquilibrium (fun u ↦ N.paramScalarField G u lam) (x lam) ∧
        deriv (fun Y ↦ F (Y, 0, 0)) 0 < 0) := by
  intro y
  let xS : ℝ → Fin (k + 1) → ℝ := fun lam i ↦ x lam (ι i)
  let a : ℝ := deriv (fun Y ↦ F (Y, 0, 0)) 0
  have hF_sm : ContDiff ℝ ∞ F := (isAdmissibleAuxResponse_iff.mp hF).1
  have hy_eq := eventually_augAux_eq_zero_auxImplicitBranch hk hF ha hx0
  have hd0 := tendsto_vertical_deriv_auxImplicitBranch hk hF ha hx0 0
  have hd1 := tendsto_vertical_deriv_auxImplicitBranch hk hF ha hx0 1
  have hev_sign : ∀ᶠ lam in 𝓝[>] (0 : ℝ),
      (∀ s : Fin 2,
        deriv (fun u ↦ F (u, sliceCoord hk xS s lam, lam)) (y lam s) ≠ 0) ∧
      ((∀ s : Fin 2,
        deriv (fun u ↦ F (u, sliceCoord hk xS s lam, lam)) (y lam s) < 0) ↔ a < 0) := by
    rcases lt_or_gt_of_ne ha with ha_neg | ha_pos
    · filter_upwards [hd0.eventually (Iio_mem_nhds ha_neg),
        hd1.eventually (Iio_mem_nhds ha_neg)] with lam h0 h1
      have hall : ∀ s : Fin 2,
          deriv (fun u ↦ F (u, sliceCoord hk xS s lam, lam)) (y lam s) < 0 := fun s ↦ by
        rcases fin2_eq_zero_or_one s with rfl | rfl <;> assumption
      exact ⟨fun s ↦ (hall s).ne, ⟨fun _ ↦ ha_neg, fun _ ↦ hall⟩⟩
    · filter_upwards [hd0.eventually (Ioi_mem_nhds ha_pos),
        hd1.eventually (Ioi_mem_nhds ha_pos)] with lam h0 h1
      refine ⟨fun s ↦ ?_, ⟨fun hall ↦ absurd (hall 0) (not_lt_of_gt h0),
        fun hneg ↦ absurd hneg (not_lt_of_gt ha_pos)⟩⟩
      rcases fin2_eq_zero_or_one s with rfl | rfl
      · exact h0.ne'
      · exact h1.ne'
  filter_upwards [hy_eq, hev_sign] with lam hF_zero ⟨hd_ne, hd_iff⟩
  let g : (V → ℝ) → (V → ℝ) := fun u ↦ N.paramScalarField G u lam
  let h : Fin 2 → (V → ℝ) × ℝ → ℝ
    | ⟨0, _⟩ => fun p ↦ F (p.2, evenSlice (p.1 ∘ ι), lam)
    | ⟨1, _⟩ => fun p ↦ evalOdd hk (fun X ↦ F (p.2, X, lam)) (oddSlice (p.1 ∘ ι))
  have hconj : (fun p ↦ augStateEquiv V
      (augParamScalarField N hk ι G F ((augStateEquiv V).symm p) lam)) =
      ODE.decoupledCascade g h := by
    ext ⟨u, v⟩ : 1
    rcases augStateEquiv_augParamScalarField N hk ι G F u v lam with ⟨h1, h20, h21⟩
    refine Prod.ext h1 (funext fun s ↦ ?_)
    rcases fin2_eq_zero_or_one s with rfl | rfl
    · exact h20
    · exact h21
  have hz_eq : augStateEquiv V (Sum.elim (x lam) (y lam)) = (x lam, y lam) :=
    augStateEquiv_sumElim (x lam) (y lam)
  rw [← ODE.isAsympStableEquilibrium_conj_iff (augStateEquiv V), hconj, hz_eq]
  have hg_cd : ContDiff ℝ 1 g := ((hG.slice lam).contDiff_scalarField).of_le (by decide)
  have hh_cd : ∀ s : Fin 2, ContDiff ℝ 1 (h s) := fun s ↦ by
    rcases fin2_eq_zero_or_one s with rfl | rfl
    · refine (hF_sm.comp (contDiff_snd.prodMk (ContDiff.prodMk ?_ contDiff_const))).of_le
        (by decide)
      refine contDiff_pi.mpr fun σ ↦ contDiff_pi.mpr fun j ↦ ?_
      simp_rw [evenSlice_apply, permSlice_apply, Function.comp_apply]
      exact (contDiff_apply ℝ (fun _ : V ↦ ℝ) (ι (σ.1 j.succ))).comp contDiff_fst
    · change ContDiff ℝ 1 (fun p : (V → ℝ) × ℝ ↦
        evalOdd hk (fun X ↦ F (p.2, X, lam)) (oddSlice (p.1 ∘ ι)))
      simp_rw [evalOdd_def]
      refine (hF_sm.comp (contDiff_snd.prodMk (ContDiff.prodMk ?_ contDiff_const))).of_le
        (by decide)
      refine contDiff_pi.mpr fun σ ↦ contDiff_pi.mpr fun j ↦ ?_
      simp_rw [Function.comp_apply, oddSlice_apply, permSlice_apply]
      exact (contDiff_apply ℝ (fun _ : V ↦ ℝ) (ι ((oddPermEquiv hk σ).1 j.succ))).comp
        contDiff_fst
  have hh0 : ∀ s : Fin 2, h s (x lam, y lam s) = 0 := fun s ↦ by
    rcases fin2_eq_zero_or_one s with rfl | rfl
    · exact hF_zero.1
    · exact hF_zero.2
  have hderiv_eq : ∀ s : Fin 2,
      deriv (fun u ↦ h s (x lam, u)) (y lam s) =
        deriv (fun u ↦ F (u, sliceCoord hk xS s lam, lam)) (y lam s) := fun s ↦ by
    rcases fin2_eq_zero_or_one s with rfl | rfl
    · rw [sliceCoord_zero]; rfl
    · change deriv (fun u ↦ evalOdd hk (fun X ↦ F (u, X, lam)) (oddSlice (x lam ∘ ι)))
          (y lam 1) = _
      simp_rw [evalOdd_def, sliceCoord_one]; rfl
  by_cases hgx : g (x lam) = 0
  · rw [ODE.isAsympStableEquilibrium_decoupledCascade_iff hg_cd hh_cd hgx hh0
      (fun s ↦ (hderiv_eq s).trans_ne (hd_ne s))]
    simp_rw [hderiv_eq]
    exact and_congr_right fun _ ↦ hd_iff
  · refine ⟨fun hst ↦ False.elim (hgx (congrArg Prod.fst hst.1)),
      fun ⟨hst_g, _⟩ ↦ False.elim (hgx hst_g.1)⟩

/-- **Partial-core reluctant bifurcation theorem (Remark 5)**:
let `N : Hypernetwork V H` be a finite hypernetwork, `2 ≤ k`, `ι : Fin (k + 1) → V` a tuple of
core nodes, `G` a smooth parametric response family on `N`, and `x : ℝ → V → ℝ` a local core
steady-state branch whose restriction `fun lam i ↦ x lam (ι i)` is fully synchrony-breaking and
satisfies `HasPuiseuxAnsatz`. Then there exist a jet order `K ≥ 1` and an open dense set
`U ⊆ AuxJetSpace k K` such that for every admissible auxiliary response `F` with
`auxJetExtract k K F ∈ U`, the canonical continuation `z(lam) = Sum.elim (x lam) (y lam)` solves
`augParamScalarField N _ ι G F (z lam) lam = 0` near `0⁺`, is locally unique among continuations
with `y'(lam) → 0`, satisfies `y_0(lam), y_1(lam) ~ lam ^ genericComponentOrder (x · ∘ ι)` and
`y_0(lam) - y_1(lam) ~ lam ^ asynchronyOrder (x · ∘ ι)`, and is locally asymptotically stable iff
`x(lam)` is locally asymptotically stable for `N.paramScalarField G` and
`deriv (fun Y ↦ F (Y, 0, 0)) 0 < 0`. -/
theorem exists_open_dense_reluctantBifurcation_partialAugmented
    {V H : Type*} [Fintype V] [Fintype H] (N : Hypernetwork V H)
    {k : ℕ} (hk : 2 ≤ k) (ι : Fin (k + 1) → V)
    {G : N.ScalarParamResponseFamily} (hG : N.IsSmoothParamScalarResponse G)
    {x : ℝ → V → ℝ}
    (hx_eq : ∀ᶠ lam in 𝓝[>] (0 : ℝ), N.paramScalarField G (x lam) lam = 0)
    (hx_sync : IsFullySyncBreaking (fun lam i ↦ x lam (ι i)))
    (hx_ansatz : HasPuiseuxAnsatz (fun lam i ↦ x lam (ι i))) :
    ∃ (K : ℕ) (U : Set (AuxJetSpace k K)),
      1 ≤ K ∧ IsOpen U ∧ Dense U ∧
      ∀ (F : ℝ × (EvenPerm (k + 1) → Fin k → ℝ) × ℝ → ℝ),
        IsAdmissibleAuxResponse k F → auxJetExtract k K F ∈ U →
        let y := auxImplicitBranch (by omega) F (fun lam i ↦ x lam (ι i))
        let z := fun lam ↦ Sum.elim (x lam) (y lam)
        deriv (fun Y ↦ F (Y, 0, 0)) 0 ≠ 0 ∧
        (∀ᶠ lam in 𝓝[>] (0 : ℝ),
          augParamScalarField N (by omega) ι G F (z lam) lam = 0) ∧
        (∀ y' : ℝ → Fin 2 → ℝ, Tendsto y' (𝓝[>] (0 : ℝ)) (𝓝 0) →
          (∀ᶠ lam in 𝓝[>] (0 : ℝ),
            augParamScalarField N (by omega) ι G F (Sum.elim (x lam) (y' lam)) lam = 0) →
          y' =ᶠ[𝓝[>] (0 : ℝ)] y) ∧
        HasAsymptoticPower (fun lam ↦ y lam 0)
          (genericComponentOrder (fun lam i ↦ x lam (ι i))) ∧
        HasAsymptoticPower (fun lam ↦ y lam 1)
          (genericComponentOrder (fun lam i ↦ x lam (ι i))) ∧
        HasAsymptoticPower (fun lam ↦ y lam 0 - y lam 1)
          (asynchronyOrder (fun lam i ↦ x lam (ι i))) ∧
        (∀ᶠ lam in 𝓝[>] (0 : ℝ),
          ODE.IsAsympStableEquilibrium
            (fun w ↦ augParamScalarField N (by omega) ι G F w lam) (z lam) ↔
          (ODE.IsAsympStableEquilibrium (fun u ↦ N.paramScalarField G u lam) (x lam) ∧
            deriv (fun Y ↦ F (Y, 0, 0)) 0 < 0)) := by
  let xS : ℝ → Fin (k + 1) → ℝ := fun lam i ↦ x lam (ι i)
  have hx0 : Tendsto xS (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    HasPuiseuxAnsatz.tendsto_zero (by omega) hx_sync hx_ansatz
  obtain ⟨K, U, hK1, hU_open, hU_dense, hU_gen⟩ :=
    exists_open_dense_auxJet_reluctant hk hx_sync hx_ansatz
  refine ⟨K, U, hK1, hU_open, hU_dense, fun F hF hJ ↦ ?_⟩
  obtain ⟨ha, hy0_pow, hy1_pow, hdiff_pow⟩ := hU_gen F hF hJ
  have heq_z : ∀ᶠ lam in 𝓝[>] (0 : ℝ),
      augParamScalarField N (by omega) ι G F
        (Sum.elim (x lam) (auxImplicitBranch (by omega) F xS lam)) lam = 0 := by
    filter_upwards [hx_eq,
      eventually_augAux_eq_zero_auxImplicitBranch (by omega) hF ha hx0] with lam hcore haux
    ext (v | s)
    · rw [augParamScalarField_inl]; exact congrFun hcore v
    · rcases fin2_eq_zero_or_one s with rfl | rfl
      · rw [augParamScalarField_inr_zero]; exact haux.1
      · rw [augParamScalarField_inr_one]; exact haux.2
  have huniq : ∀ y' : ℝ → Fin 2 → ℝ, Tendsto y' (𝓝[>] (0 : ℝ)) (𝓝 0) →
      (∀ᶠ lam in 𝓝[>] (0 : ℝ),
        augParamScalarField N (by omega) ι G F (Sum.elim (x lam) (y' lam)) lam = 0) →
      y' =ᶠ[𝓝[>] (0 : ℝ)] auxImplicitBranch (by omega) F xS := fun y' hy'0 haug' ↦
    eventually_eq_auxImplicitBranch_of_eq_zero (by omega) hF ha hx0 hy'0
      (haug'.mono fun lam hz ↦ by
        have h0 := congrFun hz (Sum.inr 0); rw [augParamScalarField_inr_zero] at h0
        have h1 := congrFun hz (Sum.inr 1); rw [augParamScalarField_inr_one] at h1
        exact ⟨h0, h1⟩)
  exact ⟨ha, heq_z, huniq, hy0_pow, hy1_pow, hdiff_pow,
    eventually_isAsympStable_augParamScalarField_iff N (by omega) ι hG hF ha hx0⟩

/-- **Main reluctant synchrony-breaking bifurcation theorem (Theorem 4.2)**: for any finite core
hypernetwork `N : Hypernetwork (Fin (k + 1)) H`
(`2 ≤ k`), smooth parametric core response `G`, and fully synchrony-breaking steady-state branch
`x : ℝ → Fin (k + 1) → ℝ` satisfying `HasPuiseuxAnsatz`, there exist a jet order `K ≥ 1` and an
open dense set `U ⊆ AuxJetSpace k K` such that for every admissible auxiliary response `F` on
`N.augmented _` with `auxJetExtract k K F ∈ U`, the continuation
`z(lam) = Sum.elim (x lam) (auxImplicitBranch _ F x lam)` is a locally unique steady-state branch
satisfying `y_0(lam), y_1(lam) ~ lam ^ genericComponentOrder x`,
`y_0(lam) - y_1(lam) ~ lam ^ asynchronyOrder x`, and the exact local asymptotic stability
equivalence with core stability paired with `deriv (fun Y ↦ F (Y, 0, 0)) 0 < 0`. -/
theorem exists_open_dense_reluctantBifurcation_augmented
    {H : Type*} [Fintype H] {k : ℕ} (N : Hypernetwork (Fin (k + 1)) H) (hk : 2 ≤ k)
    {G : N.ScalarParamResponseFamily} (hG : N.IsSmoothParamScalarResponse G)
    {x : ℝ → Fin (k + 1) → ℝ}
    (hx_eq : IsSteadyStateBranch (N.paramScalarField G) x)
    (hx_sync : IsFullySyncBreaking x) (hx_ansatz : HasPuiseuxAnsatz x) :
    ∃ (K : ℕ) (U : Set (AuxJetSpace k K)), 1 ≤ K ∧ IsOpen U ∧ Dense U ∧
      ∀ (F : ℝ × (EvenPerm (k + 1) → Fin k → ℝ) × ℝ → ℝ),
        IsAdmissibleAuxResponse k F → auxJetExtract k K F ∈ U →
        let y := auxImplicitBranch (by omega) F x
        let z := fun lam ↦ Sum.elim (x lam) (y lam)
        deriv (fun Y ↦ F (Y, 0, 0)) 0 ≠ 0 ∧
        (∀ᶠ lam in 𝓝[>] (0 : ℝ), augParamScalarField N (by omega) id G F (z lam) lam = 0) ∧
        (∀ y' : ℝ → Fin 2 → ℝ, Tendsto y' (𝓝[>] (0 : ℝ)) (𝓝 0) →
          (∀ᶠ lam in 𝓝[>] (0 : ℝ),
            augParamScalarField N (by omega) id G F (Sum.elim (x lam) (y' lam)) lam = 0) →
          y' =ᶠ[𝓝[>] (0 : ℝ)] y) ∧
        HasAsymptoticPower (fun lam ↦ y lam 0) (genericComponentOrder x) ∧
        HasAsymptoticPower (fun lam ↦ y lam 1) (genericComponentOrder x) ∧
        HasAsymptoticPower (fun lam ↦ y lam 0 - y lam 1) (asynchronyOrder x) ∧
        (∀ᶠ lam in 𝓝[>] (0 : ℝ),
          ODE.IsAsympStableEquilibrium
            (fun w ↦ augParamScalarField N (by omega) id G F w lam) (z lam) ↔
          (ODE.IsAsympStableEquilibrium (fun u ↦ N.paramScalarField G u lam) (x lam) ∧
            deriv (fun Y ↦ F (Y, 0, 0)) 0 < 0)) :=
  exists_open_dense_reluctantBifurcation_partialAugmented N hk id hG
    (isSteadyStateBranch_iff.mp hx_eq) hx_sync hx_ansatz

/-- Companion specialization of Theorem 4.2 when
`genericComponentOrder x = paperHatOrder x` (for instance when `1 ≤ minCompOrder x` via
`genericComponentOrder_eq_paperHatOrder_of_one_le`, or when `∑ i, x(lam)_i ~ lam ^ minCompOrder x`
via `genericComponentOrder_eq_paperHatOrder_of_hasAsymptoticPower_sum`), yielding
`y_0(lam), y_1(lam) ~ lam ^ paperHatOrder x`. -/
theorem exists_open_dense_reluctantBifurcation_augmented_paperHatOrder
    {H : Type*} [Fintype H] {k : ℕ} (N : Hypernetwork (Fin (k + 1)) H) (hk : 2 ≤ k)
    {G : N.ScalarParamResponseFamily} (hG : N.IsSmoothParamScalarResponse G)
    {x : ℝ → Fin (k + 1) → ℝ}
    (hx_eq : IsSteadyStateBranch (N.paramScalarField G) x)
    (hx_sync : IsFullySyncBreaking x) (hx_ansatz : HasPuiseuxAnsatz x)
    (hHat : genericComponentOrder x = paperHatOrder x) :
    ∃ (K : ℕ) (U : Set (AuxJetSpace k K)), 1 ≤ K ∧ IsOpen U ∧ Dense U ∧
      ∀ (F : ℝ × (EvenPerm (k + 1) → Fin k → ℝ) × ℝ → ℝ),
        IsAdmissibleAuxResponse k F → auxJetExtract k K F ∈ U →
        let y := auxImplicitBranch (by omega) F x
        let z := fun lam ↦ Sum.elim (x lam) (y lam)
        deriv (fun Y ↦ F (Y, 0, 0)) 0 ≠ 0 ∧
        (∀ᶠ lam in 𝓝[>] (0 : ℝ), augParamScalarField N (by omega) id G F (z lam) lam = 0) ∧
        (∀ y' : ℝ → Fin 2 → ℝ, Tendsto y' (𝓝[>] (0 : ℝ)) (𝓝 0) →
          (∀ᶠ lam in 𝓝[>] (0 : ℝ),
            augParamScalarField N (by omega) id G F (Sum.elim (x lam) (y' lam)) lam = 0) →
          y' =ᶠ[𝓝[>] (0 : ℝ)] y) ∧
        HasAsymptoticPower (fun lam ↦ y lam 0) (paperHatOrder x) ∧
        HasAsymptoticPower (fun lam ↦ y lam 1) (paperHatOrder x) ∧
        HasAsymptoticPower (fun lam ↦ y lam 0 - y lam 1) (asynchronyOrder x) ∧
        (∀ᶠ lam in 𝓝[>] (0 : ℝ),
          ODE.IsAsympStableEquilibrium
            (fun w ↦ augParamScalarField N (by omega) id G F w lam) (z lam) ↔
          (ODE.IsAsympStableEquilibrium (fun u ↦ N.paramScalarField G u lam) (x lam) ∧
            deriv (fun Y ↦ F (Y, 0, 0)) 0 < 0)) := by
  rw [← hHat]
  exact exists_open_dense_reluctantBifurcation_augmented N hk hG hx_eq hx_sync hx_ansatz

end MainBifurcationTheorems

/-! ### 3. Sign-Flip Steady-State Equivalence and Stability Dichotomy (Remark 2) -/

section SignFlipDichotomy

/-- Negating an admissible auxiliary response preserves `IsAdmissibleAuxResponse`. -/
theorem isAdmissibleAuxResponse_neg {k : ℕ}
    {F : ℝ × (EvenPerm (k + 1) → Fin k → ℝ) × ℝ → ℝ}
    (hF : IsAdmissibleAuxResponse k F) : IsAdmissibleAuxResponse k (-F) := by
  rcases isAdmissibleAuxResponse_iff.mp hF with ⟨hsm, h0, hsym⟩
  exact isAdmissibleAuxResponse_iff.mpr ⟨hsm.neg, by simp [h0], fun y lam ↦
    isHalfPermInvariant_iff.mpr fun π X ↦ by simp [isHalfPermInvariant_iff.mp (hsym y lam) π X]⟩

/-- Negating the auxiliary response `-F` leaves core coordinates of `augParamScalarField`
unchanged. -/
@[simp]
theorem augParamScalarField_neg_aux_inl {V H : Type*} (N : Hypernetwork V H)
    {k : ℕ} (hk : 1 ≤ k) (ι : Fin (k + 1) → V) (G : N.ScalarParamResponseFamily)
    (F : ℝ × (EvenPerm (k + 1) → Fin k → ℝ) × ℝ → ℝ) (z : AugNode V → ℝ) (lam : ℝ) (v : V) :
    augParamScalarField N hk ι G (-F) z lam (Sum.inl v) =
      augParamScalarField N hk ι G F z lam (Sum.inl v) := by
  have hz : z = Sum.elim (fun u ↦ z (Sum.inl u)) (fun t ↦ z (Sum.inr t)) := by ext (u | t) <;> rfl
  conv_lhs => rw [hz]
  conv_rhs => rw [hz]
  rw [augParamScalarField_inl, augParamScalarField_inl]

/-- Remark 2 (`main.tex` line 518): negating the auxiliary response `-F` negates both auxiliary
components of `augParamScalarField`. -/
@[simp]
theorem augParamScalarField_neg_aux_inr {V H : Type*} (N : Hypernetwork V H)
    {k : ℕ} (hk : 1 ≤ k) (ι : Fin (k + 1) → V) (G : N.ScalarParamResponseFamily)
    (F : ℝ × (EvenPerm (k + 1) → Fin k → ℝ) × ℝ → ℝ) (z : AugNode V → ℝ) (lam : ℝ) (s : Fin 2) :
    augParamScalarField N hk ι G (-F) z lam (Sum.inr s) =
      -augParamScalarField N hk ι G F z lam (Sum.inr s) := by
  have hz : z = Sum.elim (fun u ↦ z (Sum.inl u)) (fun t ↦ z (Sum.inr t)) := by ext (u | t) <;> rfl
  conv_lhs => rw [hz]
  conv_rhs => rw [hz]
  rcases fin2_eq_zero_or_one s with rfl | rfl
  · rw [augParamScalarField_inr_zero, augParamScalarField_inr_zero]; rfl
  · rw [augParamScalarField_inr_one, augParamScalarField_inr_one, evalOdd_def, evalOdd_def]; rfl

/-- Remark 2 (`main.tex` line 518): `z` is an equilibrium of `augParamScalarField N hk ι G (-F)`
at `lam` if and only if it is an equilibrium of `augParamScalarField N hk ι G F` at `lam`. -/
@[simp]
theorem augParamScalarField_neg_aux_eq_zero_iff {V H : Type*} (N : Hypernetwork V H)
    {k : ℕ} (hk : 1 ≤ k) (ι : Fin (k + 1) → V) (G : N.ScalarParamResponseFamily)
    (F : ℝ × (EvenPerm (k + 1) → Fin k → ℝ) × ℝ → ℝ) (z : AugNode V → ℝ) (lam : ℝ) :
    augParamScalarField N hk ι G (-F) z lam = 0 ↔
      augParamScalarField N hk ι G F z lam = 0 := by
  simp only [funext_iff, Sum.forall, Pi.zero_apply, augParamScalarField_neg_aux_inl,
    augParamScalarField_neg_aux_inr, neg_eq_zero]

/-- Steady-state branch equivalence between `(G, -F)` and `(G, F)` as `lam → 0⁺`. -/
theorem eventually_augParamScalarField_neg_aux_eq_zero_iff {V H : Type*} (N : Hypernetwork V H)
    {k : ℕ} (hk : 1 ≤ k) (ι : Fin (k + 1) → V) (G : N.ScalarParamResponseFamily)
    (F : ℝ × (EvenPerm (k + 1) → Fin k → ℝ) × ℝ → ℝ) (z : ℝ → AugNode V → ℝ) :
    (∀ᶠ lam in 𝓝[>] (0 : ℝ), augParamScalarField N hk ι G (-F) (z lam) lam = 0) ↔
      (∀ᶠ lam in 𝓝[>] (0 : ℝ), augParamScalarField N hk ι G F (z lam) lam = 0) :=
  eventually_congr (Eventually.of_forall fun lam ↦
    augParamScalarField_neg_aux_eq_zero_iff N hk ι G F (z lam) lam)

/-- **Sign-flip stability dichotomy (Remark 2, `main.tex` lines 519–521)**: if `x(lam)` is
eventually locally asymptotically stable for the core field `N.paramScalarField G` and
`deriv (fun Y ↦ F (Y, 0, 0)) 0 ≠ 0`, then the augmented steady-state continuation
`z(lam) = Sum.elim (x lam) (auxImplicitBranch hk F (fun t i ↦ x t (ι i)) lam)` is eventually
locally asymptotically stable either for `augParamScalarField N hk ι G F` or for
`augParamScalarField N hk ι G (-F)`. -/
theorem eventually_isAsympStable_augParamScalarField_or_neg
    {V H : Type*} [Fintype V] [Fintype H] (N : Hypernetwork V H)
    {k : ℕ} (hk : 1 ≤ k) (ι : Fin (k + 1) → V)
    {G : N.ScalarParamResponseFamily} (hG : N.IsSmoothParamScalarResponse G)
    {F : ℝ × (EvenPerm (k + 1) → Fin k → ℝ) × ℝ → ℝ}
    (hF : IsAdmissibleAuxResponse k F) (ha : deriv (fun Y ↦ F (Y, 0, 0)) 0 ≠ 0)
    {x : ℝ → V → ℝ} (hx0 : Tendsto (fun lam i ↦ x lam (ι i)) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hx_stab : ∀ᶠ lam in 𝓝[>] (0 : ℝ),
      ODE.IsAsympStableEquilibrium (fun u ↦ N.paramScalarField G u lam) (x lam)) :
    let z := fun lam ↦ Sum.elim (x lam) (auxImplicitBranch hk F (fun t i ↦ x t (ι i)) lam)
    (∀ᶠ lam in 𝓝[>] (0 : ℝ),
      ODE.IsAsympStableEquilibrium (fun w ↦ augParamScalarField N hk ι G F w lam) (z lam)) ∨
    (∀ᶠ lam in 𝓝[>] (0 : ℝ),
      ODE.IsAsympStableEquilibrium (fun w ↦ augParamScalarField N hk ι G (-F) w lam) (z lam)) := by
  intro z
  let xS : ℝ → Fin (k + 1) → ℝ := fun t i ↦ x t (ι i)
  rcases lt_or_gt_of_ne ha with ha_neg | ha_pos
  · left
    filter_upwards [eventually_isAsympStable_augParamScalarField_iff N hk ι hG hF ha hx0,
      hx_stab] with lam hiff hst
    exact hiff.mpr ⟨hst, ha_neg⟩
  · right
    have hF_neg : IsAdmissibleAuxResponse k (-F) := isAdmissibleAuxResponse_neg hF
    have hd_neg : deriv (fun Y ↦ (-F) (Y, 0, 0)) 0 = -deriv (fun Y ↦ F (Y, 0, 0)) 0 := by
      change deriv (-(fun Y ↦ F (Y, 0, 0))) 0 = _; exact deriv.neg
    have ha_neg' : deriv (fun Y ↦ (-F) (Y, 0, 0)) 0 ≠ 0 := by rw [hd_neg]; exact neg_ne_zero.mpr ha
    have hy0 := tendsto_auxImplicitBranch_zero hk hF ha hx0
    have hy_sol_neg : ∀ᶠ lam in 𝓝[>] (0 : ℝ),
        (-F) (auxImplicitBranch hk F xS lam 0, evenSlice (xS lam), lam) = 0 ∧
        evalOdd hk (fun X ↦ (-F) (auxImplicitBranch hk F xS lam 1, X, lam))
          (oddSlice (xS lam)) = 0 :=
      (eventually_augAux_eq_zero_auxImplicitBranch hk hF ha hx0).mono fun lam ⟨h0, h1⟩ ↦
        ⟨neg_eq_zero.mpr h0, by rw [evalOdd_def] at h1 ⊢; exact neg_eq_zero.mpr h1⟩
    have hy_eq : auxImplicitBranch hk F xS =ᶠ[𝓝[>] (0 : ℝ)] auxImplicitBranch hk (-F) xS :=
      eventually_eq_auxImplicitBranch_of_eq_zero hk hF_neg ha_neg' hx0 hy0 hy_sol_neg
    filter_upwards [eventually_isAsympStable_augParamScalarField_iff N hk ι hG hF_neg ha_neg' hx0,
      hx_stab, hy_eq] with lam hiff hst hyeq
    change ODE.IsAsympStableEquilibrium _ (Sum.elim (x lam) (auxImplicitBranch hk F xS lam))
    rw [hyeq]
    exact hiff.mpr ⟨hst, by linarith [hd_neg]⟩

end SignFlipDichotomy

/-! ### 4. Cubic Reluctant Splitting for Three-Node Linear-Order Cores (Example 4.3) -/

section CubicReluctantExample

private lemma isFullySyncBreaking_of_linear_isBigO {x : ℝ → Fin 3 → ℝ} {D : Fin 3 → ℝ}
    (hD : Function.Injective D)
    (hO : ∀ i : Fin 3, (fun lam ↦ x lam i - D i * lam) =O[𝓝[>] (0 : ℝ)] (fun lam ↦ lam ^ (2 : ℝ))) :
    IsFullySyncBreaking x ∧
      (∀ {i j : Fin 3}, i ≠ j → HasAsymptoticPower (fun lam ↦ x lam i - x lam j) 1) := by
  have hpow : ∀ {i j : Fin 3}, i ≠ j → HasAsymptoticPower (fun lam ↦ x lam i - x lam j) 1 := by
    intro i j hij
    refine ⟨D i - D j, sub_ne_zero.mpr (hD.ne hij), ?_⟩
    have hsub_O : (fun lam ↦ (x lam i - D i * lam) - (x lam j - D j * lam)) =O[𝓝[>] (0 : ℝ)]
        (fun lam ↦ lam ^ (2 : ℝ)) := (hO i).sub (hO j)
    refine (hsub_O.trans_isLittleO (isLittleO_rpow_gt one_lt_two)).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_pos_nhdsGT] with lam _
    rw [Real.rpow_one]; ring
  exact ⟨fun i j hji ↦ ⟨1, zero_lt_one, hpow hji.ne'⟩, hpow⟩

/-- **Example 4.3 exponent calculation (`main.tex` lines 525–533)**: for any three-node branch
`x : ℝ → Fin 3 → ℝ` satisfying `x_i(lam) = D_i * lam + O(lam^2)` as `lam → 0⁺` with pairwise
distinct slopes `D : Fin 3 → ℝ` (`Function.Injective D`) and `HasPuiseuxAnsatz x`, `x` is fully
synchrony-breaking with `pairOrder x 1 0 = 1`, `pairOrder x 2 0 = 1`, `pairOrder x 2 1 = 1`,
`asynchronyOrder x = 3`, `minCompOrder x = 1`, `paperHatOrder x = 1`, and
`genericComponentOrder x = 1`. -/
theorem example_cubic_reluctant_orders {x : ℝ → Fin 3 → ℝ} {D : Fin 3 → ℝ}
    (hD : Function.Injective D)
    (hO : ∀ i : Fin 3, (fun lam ↦ x lam i - D i * lam) =O[𝓝[>] (0 : ℝ)] (fun lam ↦ lam ^ (2 : ℝ)))
    (hA : HasPuiseuxAnsatz x) :
    IsFullySyncBreaking x ∧ pairOrder x 1 0 = 1 ∧ pairOrder x 2 0 = 1 ∧ pairOrder x 2 1 = 1 ∧
      asynchronyOrder x = 3 ∧ minCompOrder x = 1 ∧ paperHatOrder x = 1 ∧
      genericComponentOrder x = 1 := by
  obtain ⟨hx_sync, hpow_sub⟩ := isFullySyncBreaking_of_linear_isBigO hD hO
  have hp10 : pairOrder x 1 0 = 1 :=
    pairOrder_eq_of_hasAsymptoticPower zero_lt_one (hpow_sub (by decide))
  have hp20 : pairOrder x 2 0 = 1 :=
    pairOrder_eq_of_hasAsymptoticPower zero_lt_one (hpow_sub (by decide))
  have hp21 : pairOrder x 2 1 = 1 :=
    pairOrder_eq_of_hasAsymptoticPower zero_lt_one (hpow_sub (by decide))
  have hasync : asynchronyOrder x = 3 := by
    have hI0 : Finset.Iio (0 : Fin 3) = ∅ := by ext j; fin_cases j <;> decide
    have hI1 : Finset.Iio (1 : Fin 3) = {0} := by ext j; fin_cases j <;> decide
    have hI2 : Finset.Iio (2 : Fin 3) = {0, 1} := by ext j; fin_cases j <;> decide
    rw [asynchronyOrder_def, Fin.sum_univ_three, hI0, hI1, hI2, Finset.sum_empty,
      Finset.sum_singleton, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), hp10, hp20, hp21]
    norm_num
  have hx_O1 : ∀ i : Fin 3, (fun lam ↦ x lam i) =O[𝓝[>] (0 : ℝ)] (fun lam ↦ lam ^ (1 : ℝ)) :=
    fun i ↦ by
      have hlin : (fun lam : ℝ ↦ D i * lam) =O[𝓝[>] (0 : ℝ)] (fun lam ↦ lam ^ (1 : ℝ)) :=
        ((isBigO_refl (fun lam : ℝ ↦ lam ^ (1 : ℝ)) (𝓝[>] 0)).const_mul_left (D i)).congr'
          (eventually_pos_nhdsGT.mono fun lam _ ↦ by
            change D i * lam ^ (1 : ℝ) = D i * lam; rw [Real.rpow_one]) EventuallyEq.rfl
      exact (((hO i).trans (isBigO_rpow_ge one_le_two)).add hlin).congr_left fun lam ↦
        sub_add_cancel (x lam i) (D i * lam)
  have hge1 : ∀ i : Fin 3, (1 : WithTop ℝ) ≤ compOrder x i := fun i ↦ by
    classical
    rw [compOrder_def]; split_ifs with hex
    · exact WithTop.coe_le_coe.mpr (le_of_not_gt fun hlt ↦
        not_hasAsymptoticPower_of_isBigO_gt (hx_O1 i) hlt (Classical.choose_spec hex).2)
    · exact le_top
  have hmin_ge : 1 ≤ minCompOrder x := by
    obtain ⟨i₀, hi₀⟩ := exists_compOrder_eq_minCompOrder (by decide) hx_sync hA
    exact WithTop.coe_le_coe.mp (hi₀ ▸ hge1 i₀)
  obtain ⟨i₁, hDi₁⟩ : ∃ i₁ : Fin 3, D i₁ ≠ 0 := by
    by_cases h0 : D 0 = 0
    · exact ⟨1, fun h1 ↦ absurd (hD (h1.trans h0.symm)) (by decide)⟩
    · exact ⟨0, h0⟩
  have hpow_i₁ : HasAsymptoticPower (fun lam ↦ x lam i₁) 1 :=
    ⟨D i₁, hDi₁, ((hO i₁).trans_isLittleO (isLittleO_rpow_gt one_lt_two)).congr'
      (eventually_pos_nhdsGT.mono fun lam _ ↦ by
        change x lam i₁ - D i₁ * lam = x lam i₁ - D i₁ * lam ^ (1 : ℝ); rw [Real.rpow_one])
      EventuallyEq.rfl⟩
  have hmin_le : minCompOrder x ≤ 1 := WithTop.coe_le_coe.mp
    ((coe_minCompOrder_le_compOrder (by decide) hx_sync hA i₁).trans_eq
      (compOrder_eq_coe_of_hasAsymptoticPower zero_lt_one hpow_i₁))
  have hmin : minCompOrder x = 1 := le_antisymm hmin_le hmin_ge
  have hhat : paperHatOrder x = 1 := by rw [paperHatOrder_def, hmin, min_self]
  have hgen : genericComponentOrder x = 1 := by
    rw [genericComponentOrder_eq_paperHatOrder_of_one_le (by decide) hx_sync hA hmin.ge, hhat]
  exact ⟨hx_sync, hp10, hp20, hp21, hasync, hmin, hhat, hgen⟩

/-- Smooth convenience wrapper for `example_cubic_reluctant_orders`: any `C^∞` three-node branch
`x` at `0` with `x 0 = 0` and pairwise distinct derivatives `deriv (fun lam ↦ x lam i) 0 = D i`
automatically satisfies `HasPuiseuxAnsatz x` and has cubic order of asynchrony `3`. -/
theorem example_cubic_reluctant_orders_of_contDiffAt {x : ℝ → Fin 3 → ℝ} {D : Fin 3 → ℝ}
    (hD : Function.Injective D) (hx0 : x 0 = 0)
    (hsmooth : ∀ i : Fin 3, ContDiffAt ℝ ∞ (fun lam ↦ x lam i) 0)
    (hderiv : ∀ i : Fin 3, deriv (fun lam ↦ x lam i) 0 = D i) :
    HasPuiseuxAnsatz x ∧ IsFullySyncBreaking x ∧ pairOrder x 1 0 = 1 ∧ pairOrder x 2 0 = 1 ∧
      pairOrder x 2 1 = 1 ∧ asynchronyOrder x = 3 ∧ minCompOrder x = 1 ∧ paperHatOrder x = 1 ∧
      genericComponentOrder x = 1 := by
  have hO : ∀ i : Fin 3,
      (fun lam ↦ x lam i - D i * lam) =O[𝓝[>] (0 : ℝ)] (fun lam ↦ lam ^ (2 : ℝ)) := fun i ↦ by
    let f : ℝ → ℝ := fun lam ↦ x lam i
    have hf0 : f 0 = 0 := congrFun hx0 i
    have hc2 : ContDiffAt ℝ (2 : ℕ) f 0 := (hsmooth i).of_le (by decide)
    obtain ⟨U, hU_mem, hU_cd⟩ := hc2.contDiffOn le_rfl (by simp)
    obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp hU_mem
    let B := Metric.ball (0 : ℝ) r
    have h0_B : (0 : ℝ) ∈ B := Metric.mem_ball_self hr_pos
    have ho_nhds := (taylor_isLittleO (convex_ball 0 r) h0_B (hU_cd.mono hball)).isBigO
    rw [nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds 0 hr_pos)] at ho_nhds
    have hd1 : iteratedDerivWithin 1 f B 0 = D i := by
      rw [iteratedDerivWithin_eq_iteratedDeriv Metric.isOpen_ball.uniqueDiffOn
        (hc2.of_le (by norm_num)) h0_B, iteratedDeriv_one, hderiv i]
    let c2 : ℝ := ((2 : ℕ).factorial : ℝ)⁻¹ * iteratedDerivWithin 2 f B 0
    have hO_nhds : (fun t : ℝ ↦ f t - D i * t) =O[𝓝 (0 : ℝ)] (fun t ↦ t ^ 2) := by
      have hsum : (fun t : ℝ ↦ (f t - taylorWithinEval f 2 B 0 t) + c2 * t ^ 2) =O[𝓝 0]
          (fun t : ℝ ↦ t ^ 2) :=
        (ho_nhds.congr' EventuallyEq.rfl (Eventually.of_forall fun t ↦ by ring)).add
          ((isBigO_refl (fun t : ℝ ↦ t ^ 2) (𝓝 0)).const_mul_left c2)
      refine hsum.congr' (Eventually.of_forall fun t ↦ ?_) EventuallyEq.rfl
      simp only [taylor_within_apply, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        zero_add, iteratedDerivWithin_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one,
        sub_zero, pow_one, Nat.factorial_one, smul_eq_mul, hf0, hd1, c2]
      ring
    exact (hO_nhds.mono nhdsWithin_le_nhds).congr' EventuallyEq.rfl
      (eventually_pos_nhdsGT.mono fun lam _ ↦ by
        change lam ^ 2 = lam ^ (2 : ℝ); rw [Real.rpow_ofNat])
  have hx_sync : IsFullySyncBreaking x := (isFullySyncBreaking_of_linear_isBigO hD hO).1
  have hA : HasPuiseuxAnsatz x :=
    HasPuiseuxAnsatz.of_contDiffAt_infty (by decide) hx_sync hx0 hsmooth
  exact ⟨hA, example_cubic_reluctant_orders hD hO hA⟩

/-- **Example 4.3 (`main.tex` lines 525–541)**: for any three-node core hypernetwork
`N : Hypernetwork (Fin 3) H`, smooth parametric core response `G`, and steady-state branch
`x : ℝ → Fin 3 → ℝ` satisfying `x_i(lam) = D_i * lam + O(lam^2)` with pairwise distinct slopes `D`
and `HasPuiseuxAnsatz x`, there exist a jet order `K ≥ 1` and an open dense set
`U ⊆ AuxJetSpace 2 K` such that every admissible auxiliary response `F` with
`auxJetExtract 2 K F ∈ U` yields a steady-state branch `z(lam)` on `N.augmented _` with
`y_0(lam), y_1(lam) ~ lam ^ 1`, cubic reluctant splitting `y_0(lam) - y_1(lam) ~ lam ^ 3`, and
exact local asymptotic stability equivalence. -/
theorem exists_open_dense_cubic_reluctantBifurcation
    {H : Type*} [Fintype H] (N : Hypernetwork (Fin 3) H)
    {G : N.ScalarParamResponseFamily} (hG : N.IsSmoothParamScalarResponse G)
    {x : ℝ → Fin 3 → ℝ} {D : Fin 3 → ℝ}
    (hx_eq : IsSteadyStateBranch (N.paramScalarField G) x) (hD : Function.Injective D)
    (hO : ∀ i : Fin 3, (fun lam ↦ x lam i - D i * lam) =O[𝓝[>] (0 : ℝ)] (fun lam ↦ lam ^ (2 : ℝ)))
    (hA : HasPuiseuxAnsatz x) :
    ∃ (K : ℕ) (U : Set (AuxJetSpace 2 K)), 1 ≤ K ∧ IsOpen U ∧ Dense U ∧
      ∀ (F : ℝ × (EvenPerm 3 → Fin 2 → ℝ) × ℝ → ℝ),
        IsAdmissibleAuxResponse 2 F → auxJetExtract 2 K F ∈ U →
        let y := auxImplicitBranch (Nat.le_succ 1) F x
        let z := fun lam ↦ Sum.elim (x lam) (y lam)
        deriv (fun Y ↦ F (Y, 0, 0)) 0 ≠ 0 ∧
        (∀ᶠ lam in 𝓝[>] (0 : ℝ),
          augParamScalarField N (Nat.le_succ 1) id G F (z lam) lam = 0) ∧
        (∀ y' : ℝ → Fin 2 → ℝ, Tendsto y' (𝓝[>] (0 : ℝ)) (𝓝 0) →
          (∀ᶠ lam in 𝓝[>] (0 : ℝ),
            augParamScalarField N (Nat.le_succ 1) id G F (Sum.elim (x lam) (y' lam)) lam = 0) →
          y' =ᶠ[𝓝[>] (0 : ℝ)] y) ∧
        HasAsymptoticPower (fun lam ↦ y lam 0) 1 ∧
        HasAsymptoticPower (fun lam ↦ y lam 1) 1 ∧
        HasAsymptoticPower (fun lam ↦ y lam 0 - y lam 1) 3 ∧
        (∀ᶠ lam in 𝓝[>] (0 : ℝ),
          ODE.IsAsympStableEquilibrium
            (fun w ↦ augParamScalarField N (Nat.le_succ 1) id G F w lam) (z lam) ↔
          (ODE.IsAsympStableEquilibrium (fun u ↦ N.paramScalarField G u lam) (x lam) ∧
            deriv (fun Y ↦ F (Y, 0, 0)) 0 < 0)) := by
  obtain ⟨hx_sync, _, _, _, hasync, _, _, hgen⟩ := example_cubic_reluctant_orders hD hO hA
  have hmain := exists_open_dense_reluctantBifurcation_augmented N (le_rfl : 2 ≤ 2)
    hG hx_eq hx_sync hA
  rwa [hgen, hasync] at hmain

/-- **Intended-domain non-vacuity check on `firstExCore` (Example 4.3)**: the concrete three-node
feedforward core `firstExCore` with admissible response `firstExCoreParamResponse firstExWitnessG`
admits a rational steady-state branch `x` with distinct slopes `(1, -2, -1/2)` satisfying all
hypotheses of `exists_open_dense_cubic_reluctantBifurcation` and
`exists_open_dense_reluctantBifurcation_augmented_paperHatOrder` jointly. -/
theorem firstExCore_exists_open_dense_cubic_reluctantBifurcation :
    ∃ (x : ℝ → Fin 3 → ℝ) (K : ℕ) (U : Set (AuxJetSpace 2 K)),
      IsSteadyStateBranch
        (firstExCore.paramScalarField (firstExCoreParamResponse firstExWitnessG)) x ∧
      IsFullySyncBreaking x ∧ HasPuiseuxAnsatz x ∧
      asynchronyOrder x = 3 ∧ paperHatOrder x = 1 ∧ genericComponentOrder x = 1 ∧
      1 ≤ K ∧ IsOpen U ∧ Dense U ∧
      ∀ (F : ℝ × (EvenPerm 3 → Fin 2 → ℝ) × ℝ → ℝ),
        IsAdmissibleAuxResponse 2 F → auxJetExtract 2 K F ∈ U →
        let y := auxImplicitBranch (Nat.le_succ 1) F x
        let z := fun lam ↦ Sum.elim (x lam) (y lam)
        deriv (fun Y ↦ F (Y, 0, 0)) 0 ≠ 0 ∧
        (∀ᶠ lam in 𝓝[>] (0 : ℝ),
          augParamScalarField firstExCore (Nat.le_succ 1) id
            (firstExCoreParamResponse firstExWitnessG) F (z lam) lam = 0) ∧
        HasAsymptoticPower (fun lam ↦ y lam 0) 1 ∧
        HasAsymptoticPower (fun lam ↦ y lam 1) 1 ∧
        HasAsymptoticPower (fun lam ↦ y lam 0 - y lam 1) 3 := by
  let x : ℝ → Fin 3 → ℝ := fun lam i ↦
    if i = 0 then lam / (1 - lam)
    else if i = 1 then -lam - lam / (1 - lam)
    else (lam + (-lam - lam / (1 - lam))) / (2 - lam)
  let D : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 else if i = 1 then -2 else -(1 / 2)
  have hD : Function.Injective D := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | rfl | (dsimp [D] at hij; norm_num at hij)
  have hx0 : x 0 = 0 := by ext i; fin_cases i <;> simp [x]
  have hsmooth : ∀ i : Fin 3, ContDiffAt ℝ ∞ (fun lam ↦ x lam i) 0 := fun i ↦ by
    fin_cases i <;> dsimp [x] <;> fun_prop (disch := norm_num)
  have hd_root : HasDerivAt (fun lam : ℝ ↦ lam / (1 - lam)) 1 0 :=
    ((hasDerivAt_id' (0 : ℝ)).fun_div
      ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id' (0 : ℝ)))
      (by norm_num)).congr_deriv (by norm_num)
  have hd_x1 : HasDerivAt (fun lam : ℝ ↦ -lam - lam / (1 - lam)) (-2) 0 :=
    ((hasDerivAt_id' (0 : ℝ)).fun_neg.fun_sub hd_root).congr_deriv (by norm_num)
  have hd_x2 : HasDerivAt (fun lam : ℝ ↦ (lam + (-lam - lam / (1 - lam))) / (2 - lam))
      (-(1 / 2)) 0 :=
    (((hasDerivAt_id' (0 : ℝ)).fun_add hd_x1).fun_div
      ((hasDerivAt_const (0 : ℝ) (2 : ℝ)).fun_sub (hasDerivAt_id' (0 : ℝ)))
      (by norm_num)).congr_deriv (by norm_num)
  have hderiv : ∀ i : Fin 3, deriv (fun lam ↦ x lam i) 0 = D i := fun i ↦ by
    fin_cases i
    · exact hd_root.deriv
    · exact hd_x1.deriv
    · exact hd_x2.deriv
  obtain ⟨hA, hx_sync, _, _, _, hasync, _, hhat, hgen⟩ :=
    example_cubic_reluctant_orders_of_contDiffAt hD hx0 hsmooth hderiv
  have hx_eq : IsSteadyStateBranch
      (firstExCore.paramScalarField (firstExCoreParamResponse firstExWitnessG)) x := by
    rw [isSteadyStateBranch_iff]
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with lam hlam
    have hd1 : 1 - lam ≠ 0 := by linarith [hlam.2]
    have hd2 : 2 - lam ≠ 0 := by linarith [hlam.2]
    ext v; fin_cases v
    · change firstExCore.paramScalarField _ _ _ 0 = 0
      rw [firstExCore_paramScalarField_zero, firstExWitnessG_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, x, ↓reduceIte]
      field_simp [hd1]; ring
    · change firstExCore.paramScalarField _ _ _ 1 = 0
      rw [firstExCore_paramScalarField_one, firstExWitnessG_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, x, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte]
      field_simp [hd1]; ring
    · change firstExCore.paramScalarField _ _ _ 2 = 0
      rw [firstExCore_paramScalarField_two, firstExWitnessG_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, x, show (1 : Fin 3) ≠ 0 by decide,
        show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte]
      field_simp [hd1, hd2]; ring
  have hG := isSmoothParamScalarResponse_firstExCoreParamResponse contDiff_firstExWitnessG
  obtain ⟨K, U, hK1, hU_open, hU_dense, hU⟩ :=
    exists_open_dense_reluctantBifurcation_augmented firstExCore (le_rfl : 2 ≤ 2)
      hG hx_eq hx_sync hA
  rw [hgen, hasync] at hU
  refine ⟨x, K, U, hx_eq, hx_sync, hA, hasync, hhat, hgen, hK1, hU_open, hU_dense,
    fun F hF hJ ↦ ?_⟩
  rcases hU F hF hJ with ⟨ha, hz0, _, hy0, hy1, hdiff, _⟩
  exact ⟨ha, hz0, hy0, hy1, hdiff⟩

/-- **Intended-domain non-vacuity check with core asymptotic stability on `ex2Core`**:
instantiates `exists_open_dense_reluctantBifurcation_augmented` on the disconnected three-node
pitchfork core `ex2Core` along `ex2BranchPos` (fractional Puiseux grid `{1/2, 1, 3/2}` and proven
core `ODE.IsAsympStableEquilibrium`), yielding an open dense jet locus where reluctant splitting
`y_0 - y_1 ~ lam ^ (3/2)` holds and augmented asymptotic stability reduces to
`deriv (fun Y ↦ F (Y, 0, 0)) 0 < 0`. -/
theorem ex2Core_exists_open_dense_reluctantBifurcation :
    ∃ (K : ℕ) (U : Set (AuxJetSpace 2 K)),
      1 ≤ K ∧ IsOpen U ∧ Dense U ∧
      ∀ (F : ℝ × (EvenPerm 3 → Fin 2 → ℝ) × ℝ → ℝ),
        IsAdmissibleAuxResponse 2 F → auxJetExtract 2 K F ∈ U →
        let y := auxImplicitBranch (Nat.le_succ 1) F ex2BranchPos
        let z := fun lam ↦ Sum.elim (ex2BranchPos lam) (y lam)
        deriv (fun Y ↦ F (Y, 0, 0)) 0 ≠ 0 ∧
        (∀ᶠ lam in 𝓝[>] (0 : ℝ),
          augParamScalarField ex2Core (Nat.le_succ 1) id
            (slotCoreParamResponse ex2Source ex2CoreG) F (z lam) lam = 0) ∧
        HasAsymptoticPower (fun lam ↦ y lam 0) 1 ∧
        HasAsymptoticPower (fun lam ↦ y lam 1) 1 ∧
        HasAsymptoticPower (fun lam ↦ y lam 0 - y lam 1) (3 / 2) ∧
        (∀ᶠ lam in 𝓝[>] (0 : ℝ),
          ODE.IsAsympStableEquilibrium
            (fun w ↦ augParamScalarField ex2Core (Nat.le_succ 1) id
              (slotCoreParamResponse ex2Source ex2CoreG) F w lam) (z lam) ↔
          deriv (fun Y ↦ F (Y, 0, 0)) 0 < 0) := by
  have hG := isSmoothParamScalarResponse_slotCoreParamResponse ex2Source contDiff_ex2CoreG
  rcases ex2BranchPos_invariants with ⟨hx_sync, _, _, _, hasync, _, hA, _, hgen⟩
  have hcore := ex2AugBranchPos_stability_and_asymptotics.1
  have hx_eq : IsSteadyStateBranch
      (ex2Core.paramScalarField (slotCoreParamResponse ex2Source ex2CoreG)) ex2BranchPos := by
    rw [isSteadyStateBranch_iff, ← ex2CoreField_def]
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 2)] with lam hlam
    exact (hcore lam hlam).1
  have hx_st : ∀ᶠ lam in 𝓝[>] (0 : ℝ),
      ODE.IsAsympStableEquilibrium
        (fun u ↦ ex2Core.paramScalarField (slotCoreParamResponse ex2Source ex2CoreG) u lam)
        (ex2BranchPos lam) := by
    rw [← ex2CoreField_def]
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 2)] with lam hlam
    exact (hcore lam hlam).2.1
  obtain ⟨K, U, hK1, hU_open, hU_dense, hU⟩ :=
    exists_open_dense_reluctantBifurcation_augmented ex2Core (le_rfl : 2 ≤ 2)
      hG hx_eq hx_sync hA
  rw [hgen, hasync] at hU
  refine ⟨K, U, hK1, hU_open, hU_dense, fun F hF hJ ↦ ?_⟩
  rcases hU F hF hJ with ⟨ha, hz0, _, hy0, hy1, hdiff, hst_iff⟩
  refine ⟨ha, hz0, hy0, hy1, hdiff, ?_⟩
  filter_upwards [hst_iff, hx_st] with lam hiff hst
  exact hiff.trans ⟨And.right, fun hneg ↦ ⟨hst, hneg⟩⟩

end CubicReluctantExample

end Papers.arxiv_2311_17186.Hypernetwork
