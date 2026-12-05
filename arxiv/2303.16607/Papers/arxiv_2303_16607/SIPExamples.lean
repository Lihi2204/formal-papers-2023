module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seonwoo Kim, Federico Sau, "Spectral gap of
   the symmetric inclusion process", arXiv:2303.16607, https://arxiv.org/abs/2303.16607, DOI:
   https://doi.org/10.1214/24-aap2085. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_16607.SIPBounds

import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Mean-Field Complete Graph Spectrum, Segment Sharpness, and Spectral Decomposition Witnesses

Formalization of the concrete graph examples from Section 1.3.4 of Kim and Sau (arXiv:2303.16607)
together with explicit finite-graph witnesses for iterated annihilation scaling and
shared-eigenvalue subspace mixing, proved under standard Lean axioms.

## Main declarations

* `completeGraphWeight`, `completeGraphEigenvalue`,
  `neg_sipGen_completeGraphWeight_of_mem_ker_creOp`, `gapRW_completeGraphWeight`,
  `isEigenvalue_neg_sipGen_completeGraphWeight_iff`, `gapSIPk_completeGraphWeight`,
  `aldous_identity_SIP_completeGraphWeight`: exact spectrum of $-L_k$ and all-$\alpha$ spectral gap
  identity $\mathrm{gap}_{\mathrm{SIP}} = \mathrm{gap}_{\mathrm{RW}}$ on the mean-field complete
  graph $c_{x y} \equiv |V|^{-1}$.
* `p4Weight`, `p4BoundaryConfig`, `gapRW_p4Weight_ge`, `gapRW_p4Weight_shift_le`,
  `inf_gapRW_p4Weight_sharpness`: quantitative two-sided sharpness of the shifted random-walk
  spectral gap lower bound on the $4$-vertex segment $P_4$.
* `c4Weight`, `erratum_annIter_missing_factorial_counterexample`,
  `erratum_liftOne_missing_factorial_counterexample`,
  `erratum_eigenfunction_decomposition_mpr_counterexample`,
  `erratum_eigenfunction_decomposition_mp_counterexample`: explicit connected-graph witnesses for
  the $(k - \ell)!$ factor in iterated annihilation and for eigenfunctions straddling
  $\mathrm{Im}\,\mathfrak{a}_k \oplus_\perp \mathrm{Ker}\,\mathfrak{a}_{k-1}^\dagger$.
-/

public section

noncomputable section

open scoped BigOperators
open Finset ProbabilityTheory

namespace Papers.arxiv_2303_16607

/-! ### 1. Mean-field complete graph explicit spectrum and all-`α` Aldous identity -/

section CompleteGraph

/-- Uniform mean-field edge weights $c_{x y} = |V|^{-1}$ on the complete graph over `V`. -/
def completeGraphWeight (V : Type*) [Fintype V] (_ _ : V) : ℝ :=
  (Fintype.card V : ℝ)⁻¹

/-- Definitional expansion of `completeGraphWeight`. -/
theorem completeGraphWeight_def (V : Type*) [Fintype V] :
    completeGraphWeight V = fun _ _ ↦ (Fintype.card V : ℝ)⁻¹ := by rfl

/-- Evaluation formula for `completeGraphWeight`. -/
@[simp]
theorem completeGraphWeight_apply (V : Type*) [Fintype V] (x y : V) :
    completeGraphWeight V x y = (Fintype.card V : ℝ)⁻¹ := by rfl

private theorem completeGraphWeight_symm {V : Type*} [Fintype V] (x y : V) :
    completeGraphWeight V x y = completeGraphWeight V y x := by rfl

private theorem completeGraphWeight_nonneg {V : Type*} [Fintype V] (x y : V) :
    0 ≤ completeGraphWeight V x y :=
  inv_nonneg.mpr (Nat.cast_nonneg _)

/-- On any nonempty finite vertex set, `supportGraph (completeGraphWeight V)` is connected. -/
theorem supportGraph_completeGraphWeight_connected (V : Type*) [Fintype V] [Nonempty V] :
    (supportGraph (completeGraphWeight V)).Connected := by
  refine ⟨fun x y ↦ ?_⟩
  by_cases hxy : x = y
  · subst hxy
    exact SimpleGraph.Reachable.refl x
  · have hpos : (0 : ℝ) < (Fintype.card V : ℝ)⁻¹ :=
      inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
    exact SimpleGraph.Adj.reachable (by simp [hxy, hpos])

/-- Explicit eigenvalue $\frac{\ell}{|V|}(|\alpha| + \ell - 1)$ ($\ell \in \mathbb{N}$) of $-L_k$
on the mean-field complete graph. -/
def completeGraphEigenvalue (V : Type*) [Fintype V] (α : V → ℝ) (ℓ : ℕ) : ℝ :=
  ((ℓ : ℝ) / (Fintype.card V : ℝ)) * (alphaSum α + (ℓ : ℝ) - 1)

/-- Definitional expansion of `completeGraphEigenvalue`. -/
theorem completeGraphEigenvalue_def (V : Type*) [Fintype V] (α : V → ℝ) :
    completeGraphEigenvalue V α =
      fun ℓ : ℕ ↦ ((ℓ : ℝ) / (Fintype.card V : ℝ)) * (alphaSum α + (ℓ : ℝ) - 1) := by rfl

/-- Evaluation formula for `completeGraphEigenvalue`. -/
@[simp]
theorem completeGraphEigenvalue_apply (V : Type*) [Fintype V] (α : V → ℝ) (ℓ : ℕ) :
    completeGraphEigenvalue V α ℓ =
      ((ℓ : ℝ) / (Fintype.card V : ℝ)) * (alphaSum α + (ℓ : ℝ) - 1) := by rfl

/-- On the complete graph, $-L_{m+1}$ acts as multiplication by $\frac{m+1}{|V|}(|\alpha| + m)$ on
every function $f \in \mathrm{Ker}\,\mathfrak{a}_m^\dagger$. -/
theorem neg_sipGen_completeGraphWeight_of_mem_ker_creOp {V : Type*} [Fintype V] [DecidableEq V]
    {α : V → ℝ} {m : ℕ} {f : Xi V (m + 1) → ℝ} (hf : f ∈ LinearMap.ker (creOp V α m)) :
    -sipGen (completeGraphWeight V) α (m + 1) f =
      ((((m : ℝ) + 1) / (Fintype.card V : ℝ)) * (alphaSum α + m)) • f := by
  ext η
  rw [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, sipGen_apply]
  have hterm (x : V) :
      (η x : ℝ) * ∑ y : V, completeGraphWeight V x y * (α y + η y) *
          (f (moveParticle η x y) - f η) =
        (η x : ℝ) * (-(Fintype.card V : ℝ)⁻¹ * (alphaSum α + m) * f η) := by
    by_cases hx : 1 ≤ η x
    · congr 1
      let ξ : Xi V m := subSite η hx
      have hinner (y : V) :
          completeGraphWeight V x y * (α y + η y) * (f (moveParticle η x y) - f η) =
            (Fintype.card V : ℝ)⁻¹ * ((α y + ξ y) * (f (addSite ξ y) - f η)) := by
        rw [completeGraphWeight_apply]
        by_cases hyx : y = x
        · subst hyx
          have hadd : addSite ξ y = η := addSite_subSite η hx
          rw [moveParticle_self, hadd, sub_self, mul_zero, mul_zero, mul_zero]
        · have hsub : ξ y = η y := subSite_of_ne η hx hyx
          have hmov : addSite ξ y = moveParticle η x y := addSite_subSite_eq_moveParticle η hx y
          rw [hsub, hmov, mul_assoc]
      simp_rw [hinner, ← mul_sum]
      have hker : ∑ y : V, ((ξ y : ℝ) + α y) * f (addSite ξ y) = 0 := by
        simpa only [creOp_apply, Pi.zero_apply] using congrFun (LinearMap.mem_ker.mp hf) ξ
      have hsum_αξ : ∑ y : V, (α y + (ξ y : ℝ)) = alphaSum α + m := by
        rw [← alphaSum_apply, alphaSum_add_nat]
      have hsplit : ∑ y : V, (α y + (ξ y : ℝ)) * (f (addSite ξ y) - f η) =
          (∑ y : V, ((ξ y : ℝ) + α y) * f (addSite ξ y)) -
            (∑ y : V, (α y + (ξ y : ℝ))) * f η := by
        rw [sum_mul, ← sum_sub_distrib]
        exact sum_congr rfl fun _ _ ↦ by ring
      rw [hsplit, hker, hsum_αξ]
      ring
    · have hx0 : η x = 0 := by omega
      simp [hx0]
  simp_rw [hterm]
  rw [← sum_mul, ← Nat.cast_sum, η.sum_coe_eq, Nat.cast_add, Nat.cast_one, div_eq_mul_inv]
  ring

/-- Exact random-walk spectral gap $\mathrm{gap}_{\mathrm{RW}}(K_n, \alpha) = |\alpha| / |V|$ on
the mean-field complete graph for any positive site weights $\alpha > 0$. -/
theorem gapRW_completeGraphWeight {V : Type*} [Fintype V] [Nontrivial V] {α : V → ℝ}
    (hα : ∀ x : V, 0 < α x) :
    gapRW (completeGraphWeight V) α = alphaSum α / (Fintype.card V : ℝ) := by
  have hrev := isReversibleRate_rwRate completeGraphWeight_symm completeGraphWeight_nonneg hα
  have hAne : alphaSum α ≠ 0 := alphaSum_ne_zero hα
  have hprob_sum : ∑ x : V, rwProb α x = 1 := (isProbDist_rwProb hα).sum_eq_one
  have hdir_eq (f : V → ℝ) :
      revDirichletForm (rwRate (completeGraphWeight V) α) (rwProb α) f =
        (alphaSum α / (Fintype.card V : ℝ)) * revVar (rwProb α) f := by
    rw [revDirichletForm_eq_half_sum (rwProb_detailed_balance completeGraphWeight_symm),
      revVar_eq_l2Inner_sub, hprob_sum, one_mul, revMean_eq_sum_of_sum_eq_one hprob_sum,
      l2Inner_def]
    have hα_rw (y : V) : α y = alphaSum α * rwProb α y := by
      rw [rwProb_def]
      exact (mul_div_cancel₀ (α y) hAne).symm
    have h1 :
        ∑ x : V, ∑ y : V,
            rwProb α x * rwRate (completeGraphWeight V) α x y * (f x - f y) ^ 2 =
          (alphaSum α / (Fintype.card V : ℝ)) *
            ∑ x : V, ∑ y : V, rwProb α x * rwProb α y * (f x - f y) ^ 2 := by
      rw [mul_sum]
      refine sum_congr rfl fun x _ ↦ ?_
      rw [mul_sum]
      refine sum_congr rfl fun y _ ↦ ?_
      rw [rwRate_apply, completeGraphWeight_apply, hα_rw y, div_eq_mul_inv]
      ring
    have h2 :
        ∑ x : V, ∑ y : V, rwProb α x * rwProb α y * (f x - f y) ^ 2 =
          2 * ((∑ x : V, rwProb α x * (f x * f x)) - (∑ x : V, rwProb α x * f x) ^ 2) := by
      have hexp (x : V) :
          ∑ y : V, rwProb α x * rwProb α y * (f x - f y) ^ 2 =
            rwProb α x * (f x * f x) * (∑ y : V, rwProb α y) -
              (2 * ∑ y : V, rwProb α y * f y) * (rwProb α x * f x) +
              rwProb α x * (∑ y : V, rwProb α y * (f y * f y)) := by
        calc ∑ y : V, rwProb α x * rwProb α y * (f x - f y) ^ 2
            = ∑ y : V, (rwProb α x * (f x * f x) * rwProb α y -
                2 * (rwProb α x * f x) * (rwProb α y * f y) +
                rwProb α x * (rwProb α y * (f y * f y))) :=
              sum_congr rfl fun _ _ ↦ by ring
          _ = rwProb α x * (f x * f x) * (∑ y : V, rwProb α y) -
                2 * (rwProb α x * f x) * (∑ y : V, rwProb α y * f y) +
                rwProb α x * (∑ y : V, rwProb α y * (f y * f y)) := by
              simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
          _ = _ := by ring
      simp_rw [hexp, hprob_sum, mul_one, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul]
      rw [hprob_sum, one_mul]
      ring
    rw [h1, h2]
    ring
  rw [gapRW_apply]
  refine le_antisymm ?_ (le_revSpectralGap hrev.pos fun f ↦ (hdir_eq f).ge)
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne V
  let f₀ : V → ℝ := fun z ↦ if z = a then 1 else 0
  have hf₀ : ∃ x y : V, f₀ x ≠ f₀ y := ⟨a, b, by simp [f₀, hab.symm]⟩
  have hvar_pos : 0 < revVar (rwProb α) f₀ := (revVar_pos_iff hrev.pos f₀).mpr hf₀
  have hle := revSpectralGap_le_div hrev hf₀
  rwa [hdir_eq f₀, mul_div_cancel_right₀ _ hvar_pos.ne'] at hle

private theorem exists_ne_zero_mem_ker_creOp {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] {α : V → ℝ} (hα : ∀ x : V, 0 < α x) (m : ℕ) :
    ∃ g : Xi V (m + 1) → ℝ, g ≠ 0 ∧ g ∈ LinearMap.ker (creOp V α m) := by
  have hcard : Fintype.card (Xi V m) < Fintype.card (Xi V (m + 1)) := by
    obtain ⟨a, b, hab⟩ := exists_pair_ne V
    refine Fintype.card_lt_of_injective_of_notMem (fun ξ ↦ addSite ξ a) (addSite_injective a)
      (b := singleSite b (m + 1)) fun ⟨ξ, hξ⟩ ↦ ?_
    have h1 := congrArg (fun η : Xi V (m + 1) ↦ η a) hξ
    rw [addSite_self, singleSite_of_ne hab] at h1
    omega
  have hne_bot : LinearMap.ker (creOp V α m) ≠ ⊥ := fun hbot ↦ by
    have htop : LinearMap.range (annOp V m) = ⊤ := by
      have hsup := range_annOp_sup_ker_creOp_eq_top hα m
      rwa [hbot, sup_bot_eq] at hsup
    have hsurj : Function.Surjective (annOp V m) := fun f ↦
      LinearMap.mem_range.mp (by rw [htop]; trivial)
    have hfin := (LinearEquiv.ofBijective (annOp V m) ⟨annOp_injective m, hsurj⟩).finrank_eq
    rw [Module.finrank_pi, Module.finrank_pi] at hfin
    exact hcard.ne hfin
  obtain ⟨g, hg_mem, hg_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  exact ⟨g, hg_ne, hg_mem⟩

/-- Complete characterization of the eigenvalues of $-L_k$ on the mean-field complete graph:
$\lambda$ is an eigenvalue of $-L_k$ iff $\lambda = \frac{\ell}{|V|}(|\alpha| + \ell - 1)$
for some $0 \le \ell \le k$. -/
theorem isEigenvalue_neg_sipGen_completeGraphWeight_iff {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] {α : V → ℝ} (hα : ∀ x : V, 0 < α x) (k : ℕ) (lam : ℝ) :
    (∃ f : Xi V k → ℝ, f ≠ 0 ∧ -sipGen (completeGraphWeight V) α k f = lam • f) ↔
      ∃ ℓ ≤ k, lam = completeGraphEigenvalue V α ℓ := by
  induction k with
  | zero =>
    constructor
    · rintro ⟨f, hf_ne, heig⟩
      obtain ⟨η, hη⟩ := Function.ne_iff.mp hf_ne
      have h0 := congrFun heig η
      simp only [Pi.neg_apply, sipGen_zero, neg_zero, Pi.smul_apply, smul_eq_mul] at h0
      exact ⟨0, le_rfl, by simp [(mul_eq_zero.mp h0.symm).resolve_right hη]⟩
    · rintro ⟨ℓ, hℓ, rfl⟩
      obtain rfl : ℓ = 0 := Nat.le_zero.mp hℓ
      refine ⟨fun _ ↦ 1, fun h ↦ one_ne_zero (congrFun h default), ?_⟩
      ext η
      simp
  | succ m ih =>
    have hval_succ :
        ((((m : ℝ) + 1) / (Fintype.card V : ℝ)) * (alphaSum α + m)) =
          completeGraphEigenvalue V α (m + 1) := by
      rw [completeGraphEigenvalue_apply, Nat.cast_add, Nat.cast_one]
      ring
    constructor
    · rintro ⟨f, hf_ne, heig⟩
      obtain ⟨h, hh_ne, hh_eig, hmem⟩ :=
        exists_eigenfunction_in_range_annOp_or_ker_creOp completeGraphWeight_symm hα hf_ne heig
      rcases hmem with ⟨g, rfl⟩ | hker
      · have hg_ne : g ≠ 0 := fun hg0 ↦ hh_ne (by rw [hg0, map_zero])
        have hg_eig : -sipGen (completeGraphWeight V) α m g = lam • g :=
          annOp_injective m <| by
            rw [map_smul, map_neg, annOp_sipGen completeGraphWeight_symm α m g]
            exact hh_eig
        obtain ⟨ℓ, hℓ, rfl⟩ := ih.mp ⟨g, hg_ne, hg_eig⟩
        exact ⟨ℓ, Nat.le_succ_of_le hℓ, rfl⟩
      · have hker_eig := neg_sipGen_completeGraphWeight_of_mem_ker_creOp hker
        rw [hval_succ] at hker_eig
        obtain ⟨η, hη⟩ := Function.ne_iff.mp hh_ne
        have heq := congrFun (hh_eig.symm.trans hker_eig) η
        simp only [Pi.smul_apply, smul_eq_mul] at heq
        exact ⟨m + 1, le_rfl, mul_right_cancel₀ hη heq⟩
    · rintro ⟨ℓ, hℓ, rfl⟩
      rcases Nat.of_le_succ hℓ with hle_m | rfl
      · obtain ⟨g, hg_ne, hg_eig⟩ := ih.mpr ⟨ℓ, hle_m, rfl⟩
        refine ⟨annOp V m g, fun h0 ↦ hg_ne (annOp_injective m (h0.trans (map_zero _).symm)), ?_⟩
        calc -sipGen (completeGraphWeight V) α (m + 1) (annOp V m g)
            = annOp V m (-sipGen (completeGraphWeight V) α m g) := by
              rw [← annOp_sipGen completeGraphWeight_symm α m g, map_neg]
          _ = completeGraphEigenvalue V α ℓ • annOp V m g := by rw [hg_eig, map_smul]
      · obtain ⟨g, hg_ne, hg_ker⟩ := exists_ne_zero_mem_ker_creOp hα m
        refine ⟨g, hg_ne, ?_⟩
        rw [neg_sipGen_completeGraphWeight_of_mem_ker_creOp hg_ker, hval_succ]

/-- For every $k \ge 1$ and arbitrary positive site weights $\alpha > 0$, the $k$-particle SIP
spectral gap on the complete graph equals $|\alpha| / |V|$. -/
theorem gapSIPk_completeGraphWeight {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    {α : V → ℝ} (hα : ∀ x : V, 0 < α x) {k : ℕ} (hk : 1 ≤ k) :
    gapSIPk (completeGraphWeight V) α k = alphaSum α / (Fintype.card V : ℝ) := by
  refine le_antisymm
    ((gapSIPk_le_gapRW completeGraphWeight_symm completeGraphWeight_nonneg hα hk).trans_eq
      (gapRW_completeGraphWeight hα)) ?_
  have : Nontrivial (Xi V k) := nontrivial_xi hk
  have hrev := isReversibleRate_sipRate k completeGraphWeight_symm completeGraphWeight_nonneg hα
  obtain ⟨ψ, hψ_ne, _, _, hψ_eig⟩ := exists_eigenfunction_revSpectralGap hrev
  have hψ_sip :
      -sipGen (completeGraphWeight V) α k ψ = gapSIPk (completeGraphWeight V) α k • ψ := by
    rwa [sipGen_eq_jumpGenerator, gapSIPk_apply]
  obtain ⟨ℓ, _, hlam⟩ :=
    (isEigenvalue_neg_sipGen_completeGraphWeight_iff hα k _).mp ⟨ψ, hψ_ne, hψ_sip⟩
  have hgap_pos : 0 < gapSIPk (completeGraphWeight V) α k :=
    gapSIPk_pos hk (supportGraph_completeGraphWeight_connected V)
      completeGraphWeight_symm completeGraphWeight_nonneg hα
  have hℓ_pos : 1 ≤ ℓ := by
    by_contra h0
    obtain rfl : ℓ = 0 := by omega
    rw [completeGraphEigenvalue_apply] at hlam
    simp only [CharP.cast_eq_zero, zero_div, zero_mul] at hlam
    linarith
  rw [hlam, completeGraphEigenvalue_apply]
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hA_pos : 0 < alphaSum α := alphaSum_pos hα
  have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ_pos
  rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hn_pos]
  nlinarith

/-- On the mean-field complete graph, the Aldous-type spectral gap identity
$\mathrm{gap}_{\mathrm{SIP}}(K_n, \alpha) = \mathrm{gap}_{\mathrm{RW}}(K_n, \alpha)$ holds for all
positive site-weight vectors $\alpha > 0$, without any lower bound $\alpha_{\min} \ge 1$. -/
theorem aldous_identity_SIP_completeGraphWeight {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {α : V → ℝ} (hα : ∀ x : V, 0 < α x) :
    gapSIP (completeGraphWeight V) α = gapRW (completeGraphWeight V) α := by
  by_cases hnt : Nontrivial V
  · refine le_antisymm
      (gapSIP_le_gapRW completeGraphWeight_symm completeGraphWeight_nonneg hα)
      (le_gapSIP fun k hk ↦ ?_)
    rw [gapSIPk_completeGraphWeight hα (by omega), gapRW_completeGraphWeight hα]
  · rw [not_nontrivial_iff_subsingleton] at hnt
    rw [gapSIP_eq_zero_of_subsingleton, gapRW_eq_zero_of_subsingleton]

end CompleteGraph

/-! ### 2. Segment `P_4` quantitative sharpness of shifted random-walk gap bounds -/

section SegmentP4

/-- Unit edge weights on the $4$-vertex path graph $P_4 = \{0, 1, 2, 3\}$. -/
def p4Weight (i j : Fin 4) : ℝ :=
  if (i.1 + 1 = j.1) ∨ (j.1 + 1 = i.1) then 1 else 0

/-- Definitional expansion of `p4Weight`. -/
theorem p4Weight_def :
    p4Weight = fun i j : Fin 4 ↦ if (i.1 + 1 = j.1) ∨ (j.1 + 1 = i.1) then 1 else 0 := by rfl

/-- Evaluation formula for `p4Weight`. -/
@[simp]
theorem p4Weight_apply (i j : Fin 4) :
    p4Weight i j = if (i.1 + 1 = j.1) ∨ (j.1 + 1 = i.1) then 1 else 0 := by rfl

private theorem p4Weight_symm (i j : Fin 4) : p4Weight i j = p4Weight j i := by
  simp only [p4Weight_apply, or_comm]

private theorem p4Weight_nonneg (i j : Fin 4) : 0 ≤ p4Weight i j := by
  rw [p4Weight_apply]
  split_ifs <;> norm_num

/-- Connectivity of the support graph of `p4Weight` on `Fin 4`. -/
theorem supportGraph_p4Weight_connected : (supportGraph p4Weight).Connected := by
  have h01 : (supportGraph p4Weight).Adj 0 1 := by simp [supportGraph_adj]
  have h12 : (supportGraph p4Weight).Adj 1 2 := by simp [supportGraph_adj]
  have h23 : (supportGraph p4Weight).Adj 2 3 := by simp [supportGraph_adj]
  have hr0 : ∀ j : Fin 4, (supportGraph p4Weight).Reachable 0 j := fun j ↦ by
    match j with
    | ⟨0, _⟩ => exact SimpleGraph.Reachable.refl 0
    | ⟨1, _⟩ => exact h01.reachable
    | ⟨2, _⟩ => exact h01.reachable.trans h12.reachable
    | ⟨3, _⟩ => exact h01.reachable.trans (h12.reachable.trans h23.reachable)
  exact ⟨fun i j ↦ (hr0 i).symm.trans (hr0 j)⟩

/-- Endpoint-concentrated configuration $\xi_m = m \delta_0 + m \delta_3 \in \Xi_{2 m}$ on $P_4$. -/
def p4BoundaryConfig (m : ℕ) : Xi (Fin 4) (2 * m) where
  toFun i := if i = 0 ∨ i = 3 then m else 0
  sum_eq := by
    simp [Fin.sum_univ_four]
    omega

/-- Definitional expansion of `p4BoundaryConfig`. -/
theorem p4BoundaryConfig_def (m : ℕ) :
    (p4BoundaryConfig m).toFun = fun i : Fin 4 ↦ if i = 0 ∨ i = 3 then m else 0 := by rfl

/-- Evaluation formula for `p4BoundaryConfig`. -/
@[simp]
theorem p4BoundaryConfig_apply (m : ℕ) (i : Fin 4) :
    p4BoundaryConfig m i = if i = 0 ∨ i = 3 then m else 0 := by rfl

/-- Lower bound $\mathrm{gap}_{\mathrm{RW}}(P_4, a) \ge a / 2$ for uniform positive site weight
$a > 0$ on the $4$-vertex path graph $P_4$. -/
theorem gapRW_p4Weight_ge {a : ℝ} (ha : 0 < a) :
    a / 2 ≤ gapRW p4Weight (fun _ ↦ a) := by
  let α : Fin 4 → ℝ := fun _ ↦ a
  rw [gapRW_eq_revSpectralGap_alpha p4Weight (fun _ : Fin 4 ↦ ha)]
  refine le_revSpectralGap (fun _ : Fin 4 ↦ ha) fun f ↦ ?_
  have hmean : revMean α f = (f 0 + f 1 + f 2 + f 3) / 4 := by
    rw [revMean_apply, Fin.sum_univ_four, Fin.sum_univ_four]
    simp only [α]
    field_simp [ha.ne']
    ring
  have hvar :
      revVar α f =
        (a / 4) * ((f 0 - f 1) ^ 2 + (f 0 - f 2) ^ 2 + (f 0 - f 3) ^ 2 +
          (f 1 - f 2) ^ 2 + (f 1 - f 3) ^ 2 + (f 2 - f 3) ^ 2) := by
    rw [revVar_apply, l2Inner_def, hmean, Fin.sum_univ_four]
    simp only [α]
    ring
  have hdir :
      revDirichletForm (rwRate p4Weight α) α f =
        a ^ 2 * ((f 0 - f 1) ^ 2 + (f 1 - f 2) ^ 2 + (f 2 - f 3) ^ 2) := by
    rw [revDirichletForm_eq_half_sum (rwRate_detailed_balance p4Weight_symm), Fin.sum_univ_four]
    simp only [Fin.sum_univ_four, rwRate_apply, p4Weight_apply, α]
    norm_num
    ring
  rw [hvar, hdir]
  set u : ℝ := f 0 - f 1
  set v : ℝ := f 1 - f 2
  set w : ℝ := f 2 - f 3
  have huw : f 0 - f 2 = u + v := by simp [u, v]
  have hvw : f 1 - f 3 = v + w := by simp [v, w]
  have hu3 : f 0 - f 3 = u + v + w := by simp [u, v, w]
  rw [huw, hvw, hu3]
  have hsq : 0 ≤ (2 * u - v) ^ 2 + (2 * w - v) ^ 2 + (u - w) ^ 2 + 2 * v ^ 2 := by positivity
  have ha2 : 0 ≤ a ^ 2 := sq_nonneg a
  nlinarith

/-- Upper bound $\mathrm{gap}_{\mathrm{RW}}(P_4, a + \xi_m) \le \frac{2 a^2}{2 a + m}$ for the
endpoint-concentrated configuration $\xi_m = m \delta_0 + m \delta_3 \in \Xi_{2 m}$. -/
theorem gapRW_p4Weight_shift_le {a : ℝ} (ha : 0 < a) (m : ℕ) :
    gapRW p4Weight (fun i : Fin 4 ↦ a + (p4BoundaryConfig m i : ℝ)) ≤
      (2 * a ^ 2) / (2 * a + (m : ℝ)) := by
  let π : Fin 4 → ℝ := fun i ↦ a + (p4BoundaryConfig m i : ℝ)
  have hπ : ∀ i : Fin 4, 0 < π i := fun i ↦ by dsimp only [π]; positivity
  have hrev := isReversibleRate_rwRate_alpha p4Weight_symm p4Weight_nonneg hπ
  rw [gapRW_eq_revSpectralGap_alpha p4Weight hπ]
  let φ : Fin 4 → ℝ := ![-1, -1, 1, 1]
  have hφ_nc : ∃ x y : Fin 4, φ x ≠ φ y := ⟨0, 2, by norm_num [φ]⟩
  have hφ_mean : revMean π φ = 0 := by
    rw [revMean_apply, Fin.sum_univ_four]
    simp only [π, φ, p4BoundaryConfig_apply]
    norm_num
  have hφ_var : revVar π φ = 4 * a + 2 * (m : ℝ) := by
    rw [revVar_eq_l2Inner_of_revMean_eq_zero hφ_mean, l2Inner_def, Fin.sum_univ_four]
    simp only [π, φ, p4BoundaryConfig_apply]
    norm_num
    ring
  have hφ_dir : revDirichletForm (rwRate p4Weight π) π φ = 4 * a ^ 2 := by
    rw [revDirichletForm_eq_half_sum (rwRate_detailed_balance p4Weight_symm), Fin.sum_univ_four]
    simp only [Fin.sum_univ_four, rwRate_apply, p4Weight_apply, π, φ, p4BoundaryConfig_apply]
    norm_num
    ring
  have hden : 2 * a + (m : ℝ) ≠ 0 := by positivity
  calc revSpectralGap (rwRate p4Weight π) π
      ≤ revDirichletForm (rwRate p4Weight π) π φ / revVar π φ :=
        revSpectralGap_le_div hrev hφ_nc
    _ = (4 * a ^ 2) / (4 * a + 2 * (m : ℝ)) := by rw [hφ_dir, hφ_var]
    _ = (2 * a ^ 2) / (2 * a + (m : ℝ)) := by field_simp [hden]; ring

/-- Two-sided quantitative sharpness of the shifted random-walk gap bound on $P_4$: for all
$a > 0$ and $m \in \mathbb{N}$, $\inf_{\xi \in \Xi_{2m}} \mathrm{gap}_{\mathrm{RW}}(P_4, a + \xi)$
is sandwiched between $\frac{a}{a + 2 m} \mathrm{gap}_{\mathrm{RW}}(P_4, a)$ and
$\frac{4 a}{2 a + m} \mathrm{gap}_{\mathrm{RW}}(P_4, a)$. -/
theorem inf_gapRW_p4Weight_sharpness {a : ℝ} (ha : 0 < a) (m : ℕ) :
    (a / (a + 2 * (m : ℝ))) * gapRW p4Weight (fun _ ↦ a) ≤
      univ.inf' univ_nonempty
        (fun ξ : Xi (Fin 4) (2 * m) ↦ gapRW p4Weight (fun i ↦ a + (ξ i : ℝ))) ∧
    univ.inf' univ_nonempty
        (fun ξ : Xi (Fin 4) (2 * m) ↦ gapRW p4Weight (fun i ↦ a + (ξ i : ℝ))) ≤
      ((4 * a) / (2 * a + (m : ℝ))) * gapRW p4Weight (fun _ ↦ a) := by
  have hα : ∀ _ : Fin 4, 0 < a := fun _ ↦ ha
  have hmin : alphaMin (fun _ : Fin 4 ↦ a) = a :=
    le_antisymm (alphaMin_le _ 0) (le_alphaMin fun _ ↦ le_rfl)
  constructor
  · have hlo := inf_gapRW_shift_ge p4Weight_symm p4Weight_nonneg hα (2 * m)
    simpa only [hmin, Nat.cast_mul, Nat.cast_ofNat] using hlo
  · have hinf_le :
        univ.inf' univ_nonempty
            (fun ξ : Xi (Fin 4) (2 * m) ↦ gapRW p4Weight (fun i ↦ a + (ξ i : ℝ))) ≤
          gapRW p4Weight (fun i ↦ a + (p4BoundaryConfig m i : ℝ)) :=
      inf'_le _ (mem_univ (p4BoundaryConfig m))
    have hgap_ge : a ≤ 2 * gapRW p4Weight (fun _ ↦ a) := by
      have := gapRW_p4Weight_ge ha
      linarith
    have hpos_den : 0 < 2 * a + (m : ℝ) := by positivity
    calc univ.inf' univ_nonempty
            (fun ξ : Xi (Fin 4) (2 * m) ↦ gapRW p4Weight (fun i ↦ a + (ξ i : ℝ)))
        ≤ (2 * a ^ 2) / (2 * a + (m : ℝ)) := hinf_le.trans (gapRW_p4Weight_shift_le ha m)
      _ = ((2 * a) / (2 * a + (m : ℝ))) * a := by ring
      _ ≤ ((2 * a) / (2 * a + (m : ℝ))) * (2 * gapRW p4Weight (fun _ ↦ a)) :=
          mul_le_mul_of_nonneg_left hgap_ge (by positivity)
      _ = ((4 * a) / (2 * a + (m : ℝ))) * gapRW p4Weight (fun _ ↦ a) := by ring

end SegmentP4

/-! ### 3. Explicit finite-graph witnesses for iterated annihilation and subspace decomposition -/

section Counterexamples

/-- Unit edge weights on the unweighted $4$-cycle $C_4 = \mathbb{Z}/4\mathbb{Z}$. -/
def c4Weight (i j : Fin 4) : ℝ :=
  if i + 1 = j ∨ j + 1 = i then 1 else 0

/-- Definitional expansion of `c4Weight`. -/
theorem c4Weight_def :
    c4Weight = fun i j : Fin 4 ↦ if i + 1 = j ∨ j + 1 = i then 1 else 0 := by rfl

/-- Evaluation formula for `c4Weight`. -/
@[simp]
theorem c4Weight_apply (i j : Fin 4) :
    c4Weight i j = if i + 1 = j ∨ j + 1 = i then 1 else 0 := by rfl

private theorem c4Weight_symm (i j : Fin 4) : c4Weight i j = c4Weight j i := by
  simp only [c4Weight_apply, or_comm]

private theorem c4Weight_nonneg (i j : Fin 4) : 0 ≤ c4Weight i j := by
  rw [c4Weight_apply]
  split_ifs <;> norm_num

/-- Connectivity of the support graph of `c4Weight` on `Fin 4`. -/
theorem supportGraph_c4Weight_connected : (supportGraph c4Weight).Connected := by
  refine supportGraph_p4Weight_connected.mono fun i j hadj ↦ ?_
  rw [supportGraph_adj] at hadj ⊢
  refine ⟨hadj.1, ?_, ?_⟩
  · match i, j with
    | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨2, _⟩
    | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨3, _⟩ | ⟨3, _⟩, ⟨2, _⟩ => norm_num [c4Weight_apply]
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨3, _⟩
    | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨3, _⟩ | ⟨2, _⟩, ⟨0, _⟩
    | ⟨2, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨1, _⟩
    | ⟨3, _⟩, ⟨3, _⟩ => simp [p4Weight_apply] at hadj
  · match i, j with
    | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨2, _⟩
    | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨3, _⟩ | ⟨3, _⟩, ⟨2, _⟩ => norm_num [c4Weight_apply]
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨3, _⟩
    | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨3, _⟩ | ⟨2, _⟩, ⟨0, _⟩
    | ⟨2, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨1, _⟩
    | ⟨3, _⟩, ⟨3, _⟩ => simp [p4Weight_apply] at hadj

private theorem k2_rw_eigenfun :
    let c : Fin 2 → Fin 2 → ℝ := completeGraphWeight (Fin 2)
    let α : Fin 2 → ℝ := fun _ ↦ 1
    let ψ : Fin 2 → ℝ := ![1, -1]
    (-rwGen c α ψ = gapRW c α • ψ) ∧ gapRW c α = 1 := by
  intro c α ψ
  have hgap : gapRW c α = 1 := by
    rw [gapRW_completeGraphWeight (fun _ : Fin 2 ↦ zero_lt_one), alphaSum_apply]
    norm_num [α]
  refine ⟨?_, hgap⟩
  rw [hgap, one_smul]
  ext x
  match x with
  | ⟨0, _⟩ =>
    rw [Pi.neg_apply, rwGen_apply, Fin.sum_univ_two]
    norm_num [c, α, ψ]
  | ⟨1, _⟩ =>
    rw [Pi.neg_apply, rwGen_apply, Fin.sum_univ_two]
    norm_num [c, α, ψ]

/-- Explicit witness on the connected $2$-vertex complete graph (`k = 3`, `ℓ = 1`, `m = 2`)
showing that the iterated annihilation operator `annIter (Fin 2) 1 2 g` evaluates to `6` whereas
the unscaled binomial sum $\sum_{\zeta \in \Xi_1} (\prod_x \binom{\eta_x}{\zeta_x}) g(\zeta)$
evaluates to `3`, differing by the factor $(k - \ell)! = 2!$. -/
theorem erratum_annIter_missing_factorial_counterexample :
    let c : Fin 2 → Fin 2 → ℝ := completeGraphWeight (Fin 2)
    let α : Fin 2 → ℝ := fun _ ↦ 1
    let ψ : Fin 2 → ℝ := ![1, -1]
    let g : Xi (Fin 2) 1 → ℝ := fun ξ ↦ ψ (equivXiOne ξ)
    let η : Xi (Fin 2) 3 := singleSite 0 3
    (supportGraph c).Connected ∧ -rwGen c α ψ = gapRW c α • ψ ∧
      annIter (Fin 2) 1 2 g η = 6 ∧
      (∑ ζ : Xi (Fin 2) 1, (∏ x : Fin 2, (Nat.choose (η x) (ζ x) : ℝ)) * g ζ) = 3 ∧
      annIter (Fin 2) 1 2 g η ≠
        ∑ ζ : Xi (Fin 2) 1, (∏ x : Fin 2, (Nat.choose (η x) (ζ x) : ℝ)) * g ζ := by
  intro c α ψ g η
  have hann : annIter (Fin 2) 1 2 g η = 6 := by
    rw [annIter_one_apply 2 ψ η, Fin.sum_univ_two]
    simp only [η, ψ, singleSite_apply]
    norm_num
  have hbin : (∑ ζ : Xi (Fin 2) 1, (∏ x : Fin 2, (Nat.choose (η x) (ζ x) : ℝ)) * g ζ) = 3 := by
    have heq := annIter_apply_eq 1 2 g η
    rw [hann, show (Nat.factorial 2 : ℝ) = 2 by norm_num] at heq
    linarith
  exact ⟨supportGraph_completeGraphWeight_connected (Fin 2), k2_rw_eigenfun.1, hann, hbin,
    by rw [hann, hbin]; norm_num⟩

/-- Explicit witness on the connected $2$-vertex complete graph (`k = 3`) showing that lifting a
nonconstant random-walk eigenfunction via `annIter (Fin 2) 1 2` differs from `liftOneEigenfun ψ 3`
by the factor $(k - 1)! = 2! = 2$. -/
theorem erratum_liftOne_missing_factorial_counterexample :
    let c : Fin 2 → Fin 2 → ℝ := completeGraphWeight (Fin 2)
    let α : Fin 2 → ℝ := fun _ ↦ 1
    let ψ : Fin 2 → ℝ := ![1, -1]
    let g : Xi (Fin 2) 1 → ℝ := fun ξ ↦ ψ (equivXiOne ξ)
    let η : Xi (Fin 2) 3 := singleSite 0 3
    (supportGraph c).Connected ∧ -rwGen c α ψ = gapRW c α • ψ ∧
      annIter (Fin 2) 1 2 g η = 6 ∧ liftOneEigenfun ψ 3 η = 3 ∧
      annIter (Fin 2) 1 2 g ≠ liftOneEigenfun ψ 3 := by
  intro c α ψ g η
  have hann : annIter (Fin 2) 1 2 g η = 6 := by
    rw [annIter_one_apply 2 ψ η, Fin.sum_univ_two]
    simp only [η, ψ, singleSite_apply]
    norm_num
  have hlift : liftOneEigenfun ψ 3 η = 3 := by
    rw [liftOneEigenfun_singleSite]
    norm_num [ψ]
  refine ⟨supportGraph_completeGraphWeight_connected (Fin 2), k2_rw_eigenfun.1, hann, hlift, ?_⟩
  intro hfun
  have hval := congrFun hfun η
  linarith

/-- Explicit witness on the connected $2$-vertex complete graph (`k = 2`, unit site weights)
showing that membership in $\mathrm{Im}\,\mathfrak{a}_2$ does not imply being an eigenfunction of
$-L_2$: the sum of lifted eigenfunctions from distinct eigenspaces lies in
$\mathrm{Im}\,\mathfrak{a}_2 \setminus \{0\}$ yet satisfies $-L_2 f \ne \lambda f$ for all
$\lambda \in \mathbb{R}$. -/
theorem erratum_eigenfunction_decomposition_mpr_counterexample :
    let c : Fin 2 → Fin 2 → ℝ := completeGraphWeight (Fin 2)
    let α : Fin 2 → ℝ := fun _ ↦ 1
    ∃ f : Xi (Fin 2) 2 → ℝ,
      (supportGraph c).Connected ∧ f ≠ 0 ∧
        f ∈ LinearMap.range (annOp (Fin 2) 1) ∧
        ∀ lam : ℝ, -sipGen c α 2 f ≠ lam • f := by
  intro c α
  let ψ : Fin 2 → ℝ := ![1, -1]
  let g₀ : Xi (Fin 2) 1 → ℝ := fun _ ↦ 1
  let g₁ : Xi (Fin 2) 1 → ℝ := fun ξ ↦ ψ (equivXiOne ξ)
  let f : Xi (Fin 2) 2 → ℝ := annOp (Fin 2) 1 (g₀ + g₁)
  have hf_eq : f = (fun _ ↦ 2) + liftOneEigenfun ψ 2 := by
    ext η
    rw [show f η = annOp (Fin 2) 1 g₀ η + annOp (Fin 2) 1 g₁ η from
      congrFun (map_add (annOp (Fin 2) 1) g₀ g₁) η, Pi.add_apply]
    have h0 : annOp (Fin 2) 1 g₀ η = 2 := by
      dsimp only [g₀]
      rw [annOp_one]
      norm_num
    have h1 : annOp (Fin 2) 1 g₁ η = liftOneEigenfun ψ 2 η := by
      have heq := liftOneEigenfun_eq_annIter ψ 1 η
      rw [annIter_succ_apply, annIter_zero_apply] at heq
      change liftOneEigenfun ψ 2 η = (Nat.factorial 1 : ℝ)⁻¹ * annOp (Fin 2) 1 g₁ η at heq
      rw [heq]
      norm_num
    rw [h0, h1]
  have hf_0 : f (singleSite 0 2) = 4 := by
    rw [hf_eq, Pi.add_apply, liftOneEigenfun_singleSite]
    norm_num [ψ]
  have hf_1 : f (singleSite 1 2) = 0 := by
    rw [hf_eq, Pi.add_apply, liftOneEigenfun_singleSite]
    norm_num [ψ]
  have hLf : -sipGen c α 2 f = liftOneEigenfun ψ 2 := by
    obtain ⟨hψ_eig, hgap⟩ := k2_rw_eigenfun
    rw [hgap, one_smul] at hψ_eig
    have hL1 := neg_sipGen_liftOneEigenfun completeGraphWeight_symm α
      (heig := show -rwGen c α ψ = (1 : ℝ) • ψ by simpa using hψ_eig) 2
    rw [one_smul] at hL1
    rw [hf_eq, sipGen_eq_jumpGenerator, jumpGenerator_add, jumpGenerator_const, zero_add,
      ← sipGen_eq_jumpGenerator, hL1]
  refine ⟨f, supportGraph_completeGraphWeight_connected (Fin 2),
    fun h0 ↦ ?_, ⟨g₀ + g₁, rfl⟩, fun lam hlam ↦ ?_⟩
  · have hz := congrFun h0 (singleSite 0 2)
    rw [hf_0, Pi.zero_apply] at hz
    norm_num at hz
  · have hev := congrFun hlam (singleSite 1 2)
    rw [hLf, Pi.smul_apply, smul_eq_mul, hf_1, mul_zero, liftOneEigenfun_singleSite] at hev
    norm_num [ψ] at hev

/-- Explicit witness on the unweighted connected $4$-cycle $C_4$ (`k = 2`, unit site weights
$\alpha \equiv 1$) showing that $-L_2$ has a shared eigenvalue $\lambda = 4$ on both
$\mathrm{Im}\,\mathfrak{a}_2$ and $\mathrm{Ker}\,\mathfrak{a}_1^\dagger$: their sum $f$ satisfies
$-L_2 f = 4 f$ with $f \ne 0$, yet $f \notin \mathrm{Im}\,\mathfrak{a}_2$ and
$f \notin \mathrm{Ker}\,\mathfrak{a}_1^\dagger$. -/
theorem erratum_eigenfunction_decomposition_mp_counterexample :
    let α : Fin 4 → ℝ := fun _ ↦ 1
    ∃ f : Xi (Fin 4) 2 → ℝ,
      (supportGraph c4Weight).Connected ∧ f ≠ 0 ∧
        -sipGen c4Weight α 2 f = (4 : ℝ) • f ∧
        f ∉ LinearMap.range (annOp (Fin 4) 1) ∧
        f ∉ LinearMap.ker (creOp (Fin 4) α 1) := by
  intro α
  have hα : ∀ x : Fin 4, 0 < α x := fun _ ↦ zero_lt_one
  let ψ : Fin 4 → ℝ := ![1, -1, 1, -1]
  have hψ_eig : -rwGen c4Weight α ψ = (4 : ℝ) • ψ := by
    ext x
    match x with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
      rw [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, rwGen_apply, Fin.sum_univ_four]
      norm_num [c4Weight_apply, α, ψ]
  let f₁ : Xi (Fin 4) 2 → ℝ := liftOneEigenfun ψ 2
  have hf₁_range : f₁ ∈ LinearMap.range (annOp (Fin 4) 1) :=
    ⟨fun ξ ↦ ψ (equivXiOne ξ), funext fun η ↦ by
      have heq := liftOneEigenfun_eq_annIter ψ 1 η
      rw [annIter_succ_apply, annIter_zero_apply] at heq
      dsimp only [f₁]
      rw [show liftOneEigenfun ψ 2 η = liftOneEigenfun ψ (1 + 1) η from rfl, heq]
      norm_num⟩
  have hf₁_eig : -sipGen c4Weight α 2 f₁ = (4 : ℝ) • f₁ :=
    neg_sipGen_liftOneEigenfun c4Weight_symm α hψ_eig 2
  have hf₁_val : f₁ (singleSite 0 2) = 2 := by
    dsimp only [f₁]
    rw [liftOneEigenfun_singleSite]
    norm_num [ψ]
  let P : (Fin 4 → ℝ) → ℝ := fun n ↦
    (1 / 2 : ℝ) * (n 0 * (n 0 - 1) + n 2 * (n 2 - 1) - 4 * n 0 * n 2 -
      n 1 * (n 1 - 1) - n 3 * (n 3 - 1) + 4 * n 1 * n 3)
  let f₂ : Xi (Fin 4) 2 → ℝ := fun η ↦ P (fun i ↦ (η i : ℝ))
  have hf₂_val : f₂ (singleSite 0 2) = 1 := by
    dsimp only [f₂, P]
    norm_num [singleSite_apply]
  have hf₂_ker : f₂ ∈ LinearMap.ker (creOp (Fin 4) α 1) := by
    rw [LinearMap.mem_ker]
    ext ξ
    rw [← singleSite_equivXiOne ξ]
    match equivXiOne ξ with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
      rw [Pi.zero_apply, creOp_apply, Fin.sum_univ_four]
      dsimp only [f₂, P, α]
      norm_num [addSite_apply, singleSite_apply]
  have hf₂_eig : -sipGen c4Weight α 2 f₂ = (4 : ℝ) • f₂ := by
    ext η
    rw [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, sipGen_apply]
    have hmove (x y : Fin 4) (hxy : x ≠ y) :
        (η x : ℝ) * (f₂ (moveParticle η x y) - f₂ η) =
          (η x : ℝ) * (P (fun z ↦ (η z : ℝ) + (if z = y then 1 else 0) -
            (if z = x then 1 else 0)) - P (fun z ↦ (η z : ℝ))) := by
      by_cases hx : 1 ≤ η x
      · have harg : (fun z : Fin 4 ↦ (moveParticle η x y z : ℝ)) =
            fun z : Fin 4 ↦ (η z : ℝ) + (if z = y then 1 else 0) - (if z = x then 1 else 0) := by
          ext z
          rw [moveParticle_apply_of_pos hx hxy]
          by_cases hzx : z = x
          · subst hzx
            simp [hxy, Nat.cast_sub hx]
          · by_cases hzy : z = y
            · subst hzy
              simp [hzx]
            · simp [hzx, hzy]
        dsimp only [f₂]
        rw [harg]
      · have hx0 : η x = 0 := by omega
        simp [hx0]
    have hsum_η : (η 0 : ℝ) + (η 1 : ℝ) + (η 2 : ℝ) + (η 3 : ℝ) = 2 := by
      have hs := congrArg (Nat.cast (R := ℝ)) η.sum_coe_eq
      rw [Nat.cast_sum, Fin.sum_univ_four] at hs
      simpa [add_assoc] using hs
    have h3 : (η 3 : ℝ) = 2 - (η 0 : ℝ) - (η 1 : ℝ) - (η 2 : ℝ) := by linarith
    have hexpand (x : Fin 4) :
        (η x : ℝ) * ∑ y : Fin 4, c4Weight x y * (α y + η y) *
            (f₂ (moveParticle η x y) - f₂ η) =
          ∑ y : Fin 4, c4Weight x y * (α y + η y) *
            ((η x : ℝ) * (if x = y then 0 else
              P (fun z ↦ (η z : ℝ) + (if z = y then 1 else 0) - (if z = x then 1 else 0)) -
                P (fun z ↦ (η z : ℝ)))) := by
      rw [mul_sum]
      refine sum_congr rfl fun y _ ↦ ?_
      by_cases hxy : x = y
      · subst hxy
        simp
      · simp only [hxy, ↓reduceIte, ← hmove x y hxy]
        ring
    simp_rw [hexpand]
    rw [Fin.sum_univ_four]
    simp only [Fin.sum_univ_four, c4Weight_apply, α]
    dsimp only [f₂, P]
    norm_num
    rw [h3]
    ring
  refine ⟨f₁ + f₂, supportGraph_c4Weight_connected, ?_, ?_, ?_, ?_⟩
  · intro h0
    have hev := congrFun h0 (singleSite 0 2)
    rw [Pi.add_apply, hf₁_val, hf₂_val, Pi.zero_apply] at hev
    norm_num at hev
  · exact (neg_sipGen_add_eq_smul_iff c4Weight_symm hα hf₁_range hf₂_ker 4).mpr ⟨hf₁_eig, hf₂_eig⟩
  · intro hmem
    have hf₂_in : f₂ ∈ LinearMap.range (annOp (Fin 4) 1) ⊓ LinearMap.ker (creOp (Fin 4) α 1) :=
      ⟨by simpa using Submodule.sub_mem _ hmem hf₁_range, hf₂_ker⟩
    rw [range_annOp_inf_ker_creOp_eq_bot hα 1, Submodule.mem_bot] at hf₂_in
    have hev := congrFun hf₂_in (singleSite 0 2)
    rw [hf₂_val, Pi.zero_apply] at hev
    exact one_ne_zero hev
  · intro hmem
    have hf₁_in : f₁ ∈ LinearMap.range (annOp (Fin 4) 1) ⊓ LinearMap.ker (creOp (Fin 4) α 1) :=
      ⟨hf₁_range, by simpa using Submodule.sub_mem _ hmem hf₂_ker⟩
    rw [range_annOp_inf_ker_creOp_eq_bot hα 1, Submodule.mem_bot] at hf₁_in
    have hev := congrFun hf₁_in (singleSite 0 2)
    rw [hf₁_val, Pi.zero_apply] at hev
    norm_num at hev

end Counterexamples

end Papers.arxiv_2303_16607

end
