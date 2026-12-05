module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashish Gupta, Sugata Mandal, "Constant rank
   subspaces of alternating bilinear forms from Galois Theory", arXiv:2310.03340,
   https://arxiv.org/abs/2310.03340. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Papers.arxiv_2310_03340.Decompositions
public import Papers.arxiv_2310_03340.Transfer

import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots

/-!
# Theorem A, Its `k = 1` Counterexample, and Odd Half-Degree Decompositions

This module formalizes Section 4.1 (and the Theorem A statement in Section 1) of Ashish Gupta
and Sugata Mandal, *Constant rank subspaces of alternating bilinear forms from Galois Theory*
(`arXiv:2310.03340v1`), including a counterexample showing that compiled Theorem A fails at $k = 1$
(since $n = 2$ makes $\sigma$ an involution with $\dim_K(A^1) = 1$), the repaired Theorem A for odd
$k \ge 3$, and its two corollaries for $A^i$ and $\mathrm{Alt}_K(L)$ when $n = 2k$ with $k$ odd.

## Main declarations

* `Papers.«arxiv-2310.03340».finrank_skewSubspace_eq_one_of_finrank_eq_two`
* `Papers.«arxiv-2310.03340».not_exists_constRank_zero_subspace_of_finrank_eq_two`
* `Papers.«arxiv-2310.03340».not_exists_constRank_decomp_of_finrank_eq_two`
* `Papers.«arxiv-2310.03340».exists_gen_not_constRank_decomp_cyclotomicFour`
* `Papers.«arxiv-2310.03340».exists_constRank_decomp_of_finrank_eq_two_mul_odd`
* `Papers.«arxiv-2310.03340».exists_constRank_directSum_of_finrank_eq_two_mul_odd`
* `Papers.«arxiv-2310.03340».exists_constRank_decomp_of_orderOf_mod_four_eq_two`
* `Papers.«arxiv-2310.03340».exists_constRank_directSum_of_orderOf_mod_four_eq_two`
* `Papers.«arxiv-2310.03340».odd_altSubmodule_directSum_isInternal`

## Source correspondence

* Theorem A (`\label{odd dcmposn for any field}`, `\eqref{odd dcmposn for any field eq}`,
  Section 4.1):
  - Counterexample at $k = 1$: `finrank_skewSubspace_eq_one_of_finrank_eq_two`,
    `not_exists_constRank_zero_subspace_of_finrank_eq_two`,
    `not_exists_constRank_decomp_of_finrank_eq_two`,
    `exists_gen_not_constRank_decomp_cyclotomicFour`.
  - Repaired statement for odd $k \ge 3$:
    `exists_constRank_decomp_of_finrank_eq_two_mul_odd`,
    `exists_constRank_directSum_of_finrank_eq_two_mul_odd`.
* Corollary (`\label{dcompsn-Ai-for-odd}`):
  `exists_constRank_decomp_of_orderOf_mod_four_eq_two`,
  `exists_constRank_directSum_of_orderOf_mod_four_eq_two`.
* Corollary (`\label{odd dcmpsn fr any field}`):
  `odd_altSubmodule_directSum_isInternal`.

## Formalization notes

* Compiled Theorem A (`\label{odd dcmposn for any field}` in `arXiv:2310.03340v1`) states
  `k ≥ 1` with $n = 2k$ odd and asserts $A^1 = \mathcal{U}_1 \oplus \mathcal{V}_1$ into
  $k$-dimensional $n$- and $(n - 2)$-subspaces. At $k = 1$ ($n = 2$), the generator $\sigma$ of
  $\mathrm{Gal}(L / K)$ is an involution, so $\dim_K(A^1) = 1$ and $A^1$ is a $2$-subspace
  containing no nonzero form of rank $0$ (`exists_gen_not_constRank_decomp_cyclotomicFour`
  on $\mathbb{Q}(\zeta_4)/\mathbb{Q}$). Repairing to odd $k \ge 3$ makes Theorem A hold
  (`exists_constRank_decomp_of_finrank_eq_two_mul_odd`); Corollary `\label{odd dcmpsn fr any field}`
  still holds for all odd $k \ge 1$ because for $k = 1$ the index interval $[1, n/2)$ is empty and
  $\mathrm{Alt}_K(L) = B^1$.
-/

public section

namespace Papers.arxiv_2310_03340

section CounterexampleKOne

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

/-- In a cyclic quadratic field extension $L / K$ ($[L : K] = 2$), the generator $\sigma$ is an
involution, so $A^1 = \mathrm{skewSubspace}\;K\;L\;\sigma$ has dimension $1$ and is a
$2$-subspace. -/
theorem finrank_skewSubspace_eq_one_of_finrank_eq_two {σ : L ≃ₐ[K] L}
    (hσ : ∀ τ : L ≃ₐ[K] L, τ ∈ Subgroup.zpowers σ) (hn : Module.finrank K L = 2) :
    Module.finrank K (skewSubspace K L σ) = 1 ∧
      IsConstRankSubspace 2 (skewSubspace K L σ) := by
  have hord : orderOf σ = 2 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hσ, IsGalois.card_aut_eq_finrank, hn]
  refine ⟨?_, ?_⟩
  · rw [finrank_skewSubspace_of_orderOf_eq_two σ hord, hn]
  · rw [← hn]
    exact isConstRankSubspace_skewSubspace_of_orderOf_eq_two σ hord

/-- In a cyclic quadratic field extension $L / K$ ($[L : K] = 2$), $A^1$ contains no
$1$-dimensional $0$-subspace. -/
theorem not_exists_constRank_zero_subspace_of_finrank_eq_two {σ : L ≃ₐ[K] L}
    (hσ : ∀ τ : L ≃ₐ[K] L, τ ∈ Subgroup.zpowers σ) (hn : Module.finrank K L = 2) :
    ¬ ∃ V : Submodule K (LinearMap.BilinMap.altSubmodule K L K),
      V ≤ skewSubspace K L σ ∧ Module.finrank K V = 1 ∧ IsConstRankSubspace 0 V := by
  rintro ⟨V, hV_le, hV_fin, hV_rk⟩
  have hcr := (finrank_skewSubspace_eq_one_of_finrank_eq_two hσ hn).2
  have hne_bot : V ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hV_fin
    omega
  obtain ⟨f, hfV, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  have h0 : bilinRank (f : LinearMap.BilinForm K L) = 0 := hV_rk f hfV hf0
  have h2 : bilinRank (f : LinearMap.BilinForm K L) = 2 := hcr f (hV_le hfV) hf0
  omega

/-- No cyclic quadratic field extension admits a decomposition
$A^1 = U \oplus V$ into $1$-dimensional $2$- and $0$-subspaces (refuting $k = 1$ in the
unrestricted statement). -/
theorem not_exists_constRank_decomp_of_finrank_eq_two {σ : L ≃ₐ[K] L}
    (hσ : ∀ τ : L ≃ₐ[K] L, τ ∈ Subgroup.zpowers σ) (hn : Module.finrank K L = 2) :
    ¬ ∃ U V : Submodule K (LinearMap.BilinMap.altSubmodule K L K),
      U ⊔ V = skewSubspace K L σ ∧ Disjoint U V ∧
      Module.finrank K U = 1 ∧ Module.finrank K V = 1 ∧
      IsConstRankSubspace 2 U ∧ IsConstRankSubspace 0 V := by
  rintro ⟨U, V, hsup, hdisj, hU_fin, hV_fin, _, _⟩
  have hdim := (finrank_skewSubspace_eq_one_of_finrank_eq_two hσ hn).1
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq U V
  rw [hsup, disjoint_iff.mp hdisj, finrank_bot, add_zero, hdim, hU_fin, hV_fin] at hadd
  omega

/-- Concrete counterexample at $k = 1$ ($n = 2$) over $\mathbb{Q}$ (satisfying $\mathrm{char} \neq
2$): $L = \mathbb{Q}(\zeta_4)$ (`CyclotomicField 4 ℚ`) is a finite cyclic Galois extension of
degree $2 = 2 \cdot 1$ (`Odd 1`), yet for its Galois generator $\sigma$, $\dim_{\mathbb{Q}}(A^1) =
1$, no $1$-dimensional $0$-subspace lies in $A^1$, and no decomposition $A^1 = U \oplus V$ into
$1$-dimensional $2$- and $0$-subspaces exists. -/
theorem exists_gen_not_constRank_decomp_cyclotomicFour :
    ringChar ℚ ≠ 2 ∧
    IsGalois ℚ (CyclotomicField 4 ℚ) ∧
    IsCyclic (CyclotomicField 4 ℚ ≃ₐ[ℚ] CyclotomicField 4 ℚ) ∧
    Module.finrank ℚ (CyclotomicField 4 ℚ) = 2 * 1 ∧
    Odd 1 ∧
    ∃ σ : CyclotomicField 4 ℚ ≃ₐ[ℚ] CyclotomicField 4 ℚ,
      (∀ τ : CyclotomicField 4 ℚ ≃ₐ[ℚ] CyclotomicField 4 ℚ, τ ∈ Subgroup.zpowers σ) ∧
      Module.finrank ℚ (skewSubspace ℚ (CyclotomicField 4 ℚ) σ) = 1 ∧
      (¬ ∃ V : Submodule ℚ (LinearMap.BilinMap.altSubmodule ℚ (CyclotomicField 4 ℚ) ℚ),
        V ≤ skewSubspace ℚ (CyclotomicField 4 ℚ) σ ∧
        Module.finrank ℚ V = 1 ∧ IsConstRankSubspace 0 V) ∧
      (¬ ∃ U V : Submodule ℚ (LinearMap.BilinMap.altSubmodule ℚ (CyclotomicField 4 ℚ) ℚ),
        U ⊔ V = skewSubspace ℚ (CyclotomicField 4 ℚ) σ ∧ Disjoint U V ∧
        Module.finrank ℚ U = 1 ∧ Module.finrank ℚ V = 1 ∧
        IsConstRankSubspace 2 U ∧ IsConstRankSubspace 0 V) := by
  have hchar : ringChar ℚ ≠ 2 := by
    rw [ringChar.eq_zero]
    decide
  have hnz4 : NeZero ((4 : ℕ) : ℚ) := ⟨by norm_num⟩
  have hcyc_ext : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  have hgal : IsGalois ℚ (CyclotomicField 4 ℚ) :=
    IsCyclotomicExtension.isGalois {4} ℚ (CyclotomicField 4 ℚ)
  have hfin : Module.finrank ℚ (CyclotomicField 4 ℚ) = 2 := by
    rw [IsCyclotomicExtension.finrank (n := 4) (CyclotomicField 4 ℚ)
      (Polynomial.cyclotomic.irreducible_rat (by decide))]
    decide
  have hcard : Nat.card (CyclotomicField 4 ℚ ≃ₐ[ℚ] CyclotomicField 4 ℚ) = 2 := by
    rw [IsGalois.card_aut_eq_finrank, hfin]
  have hnt : Nontrivial (CyclotomicField 4 ℚ ≃ₐ[ℚ] CyclotomicField 4 ℚ) :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [hcard]; decide)
  obtain ⟨σ, hσ_ne⟩ := exists_ne (1 : CyclotomicField 4 ℚ ≃ₐ[ℚ] CyclotomicField 4 ℚ)
  have hord : orderOf σ = 2 := by
    have hdvd : orderOf σ ∣ 2 := by
      rw [← hcard]
      exact orderOf_dvd_natCard σ
    have hne1 : orderOf σ ≠ 1 := fun h1 ↦ hσ_ne (orderOf_eq_one_iff.mp h1)
    have hpos : 0 < orderOf σ := orderOf_pos σ
    have hle : orderOf σ ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  have hgen : ∀ τ : CyclotomicField 4 ℚ ≃ₐ[ℚ] CyclotomicField 4 ℚ, τ ∈ Subgroup.zpowers σ := by
    have htop : Subgroup.zpowers σ = ⊤ := by
      apply Subgroup.eq_top_of_card_eq
      rw [Nat.card_zpowers, hord, hcard]
    intro τ
    rw [htop]
    exact Subgroup.mem_top τ
  have hcyc : IsCyclic (CyclotomicField 4 ℚ ≃ₐ[ℚ] CyclotomicField 4 ℚ) := ⟨⟨σ, hgen⟩⟩
  refine ⟨hchar, hgal, hcyc, by simpa using hfin, odd_one, σ, hgen, ?_, ?_, ?_⟩
  · exact (finrank_skewSubspace_eq_one_of_finrank_eq_two hgen hfin).1
  · exact not_exists_constRank_zero_subspace_of_finrank_eq_two hgen hfin
  · exact not_exists_constRank_decomp_of_finrank_eq_two hgen hfin

end CounterexampleKOne

section TheoremARepaired

private lemma isInternal_bool_comap {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {S U V : Submodule R M} (hU : U ≤ S) (hV : V ≤ S)
    (hsup : U ⊔ V = S) (hdisj : Disjoint U V) :
    DirectSum.IsInternal (fun b : Bool ↦ (cond b U V).comap S.subtype) := by
  have hind : iSupIndep (fun b : Bool ↦ (cond b U V).comap S.subtype) := by
    refine (iSupIndep_pair Bool.false_ne_true.symm (by rintro (_ | _) <;> simp)).mpr ?_
    rw [disjoint_iff, Submodule.eq_bot_iff]
    rintro ⟨x, hx⟩ ⟨hxU, hxV⟩
    have hmem : x ∈ U ⊓ V := ⟨hxU, hxV⟩
    rw [disjoint_iff.mp hdisj, Submodule.mem_bot] at hmem
    exact Subtype.ext hmem
  have htop : (⨆ b : Bool, (cond b U V).comap S.subtype) = ⊤ := by
    rw [iSup_bool_eq, eq_top_iff]
    rintro ⟨x, hx⟩ _
    have hx' : x ∈ U ⊔ V := hsup.symm ▸ hx
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx'
    have hsum : (⟨u + v, hx⟩ : S) = ⟨u, hU hu⟩ + ⟨v, hV hv⟩ := rfl
    rw [hsum]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hu) (Submodule.mem_sup_right hv)
  exact DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind htop

private lemma norm_fixedSubfield_two_mem_range_of_mem_fixedSubfield_odd
    {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    {σ : L ≃ₐ[K] L} (hσ : ∀ τ : L ≃ₐ[K] L, τ ∈ Subgroup.zpowers σ)
    {k : ℕ} (hk : Odd k) (heven : Even (Module.finrank K L))
    {v : L} (hv : v ∈ fixedSubfield K L σ k) :
    (Algebra.norm (fixedSubfield K L σ 2) v : L) ∈ Set.range (algebraMap K L) := by
  let x : L := (Algebra.norm (fixedSubfield K L σ 2) v : L)
  have hx2 : (σ ^ 2) x = x := by
    have hmem : x ∈ fixedSubfield K L σ 2 :=
      (Algebra.norm (fixedSubfield K L σ 2) v).2
    exact (mem_fixedSubfield_iff σ 2 x).mp hmem
  have hv_k : (σ ^ k) v = v := (mem_fixedSubfield_iff σ k v).mp hv
  have hxk : (σ ^ k) x = x := by
    have hprod := algebraMap_norm_fixedSubfield_two_eq_prod hσ heven v
    change x = _ at hprod
    rw [hprod, map_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hcomm : (σ ^ k) * (σ ^ (2 * j)) = (σ ^ (2 * j)) * (σ ^ k) := by
      rw [← pow_add, ← pow_add, add_comm]
    have hact := AlgEquiv.congr_fun hcomm v
    simpa [AlgEquiv.mul_apply, hv_k] using hact
  have hfix : σ x = x := by
    obtain ⟨m, rfl⟩ := hk
    have hx2m : ∀ r : ℕ, (σ ^ (2 * r)) x = x := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
          rw [mul_add, mul_one, pow_add, AlgEquiv.mul_apply, hx2, ih]
    have hsplit : (σ ^ (2 * m + 1)) x = σ ((σ ^ (2 * m)) x) := by
      rw [pow_succ', AlgEquiv.mul_apply]
    rw [hx2m m] at hsplit
    exact hsplit.symm.trans hxk
  rw [IsGalois.mem_range_algebraMap_iff_fixed]
  intro τ
  obtain ⟨z, rfl⟩ := hσ τ
  induction z using Int.induction_on with
  | zero => simp
  | succ z ih =>
      dsimp only at ih ⊢
      rw [zpow_add, zpow_one, AlgEquiv.mul_apply, hfix, ih]
  | pred z ih =>
      have hinv : σ⁻¹ x = x := by
        apply σ.injective
        rw [AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply, hfix]
      dsimp only at ih ⊢
      rw [sub_eq_add_neg, zpow_add, zpow_neg_one, AlgEquiv.mul_apply, hinv, ih]

private lemma exists_nondegenerate_unit_fixedSubfield
    {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    {σ : L ≃ₐ[K] L} (hσ : ∀ τ : L ≃ₐ[K] L, τ ∈ Subgroup.zpowers σ)
    {k : ℕ} (hk_odd : Odd k) (hk_ge : 3 ≤ k) (hn : Module.finrank K L = 2 * k) :
    ∃ j : Lˣ,
      (∀ v ∈ fixedSubfield K L σ k, v ≠ 0 →
        ¬ (skewForm K L σ v : LinearMap.BilinForm K L).Nondegenerate) ∧
      (∀ v ∈ fixedSubfield K L σ k, v ≠ 0 →
        bilinRank (skewForm K L σ v : LinearMap.BilinForm K L) = Module.finrank K L - 2) ∧
      (∀ v ∈ fixedSubfield K L σ k, v ≠ 0 →
        (skewForm K L σ ((j : L) * v) : LinearMap.BilinForm K L).Nondegenerate) ∧
      (∀ v w : L, v ∈ fixedSubfield K L σ k → w ∈ fixedSubfield K L σ k →
        (j : L) * v = w → w = 0) := by
  have heven : Even (Module.finrank K L) := ⟨k, by rw [hn, two_mul]⟩
  have hord : orderOf σ = 2 * k := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hσ, IsGalois.card_aut_eq_finrank, hn]
  have heven_ord : Even (orderOf σ) := ⟨k, by rw [hord, two_mul]⟩
  have hV₀_norm : ∀ v ∈ fixedSubfield K L σ k,
      (Algebra.norm (fixedSubfield K L σ 2) v : L) ∈ Set.range (algebraMap K L) :=
    fun _ hv ↦ norm_fixedSubfield_two_mem_range_of_mem_fixedSubfield_odd hσ hk_odd heven hv
  have hV₀_deg : ∀ v ∈ fixedSubfield K L σ k, v ≠ 0 →
      ¬ (skewForm K L σ v : LinearMap.BilinForm K L).Nondegenerate := by
    intro v hv _
    exact (not_nondegenerate_skewForm_iff_norm_mem_range hσ v).mpr (hV₀_norm v hv)
  have hV₀_rk : ∀ v ∈ fixedSubfield K L σ k, v ≠ 0 →
      bilinRank (skewForm K L σ v : LinearMap.BilinForm K L) = Module.finrank K L - 2 := by
    intro v hv hv0
    have hrk := (bilinRank_skewForm_eq_sub_iff_not_nondegenerate σ hord hv0).mpr (hV₀_deg v hv hv0)
    have hdiv : Module.finrank K L / k = 2 := by
      rw [hn, Nat.mul_div_cancel 2 (by omega)]
    rwa [hdiv] at hrk
  obtain ⟨j, hj_nd⟩ := exists_nondegenerate_skewForm_of_even_orderOf σ heven_ord
  have hj_prod_nd : ∀ v ∈ fixedSubfield K L σ k, v ≠ 0 →
      (skewForm K L σ ((j : L) * v) : LinearMap.BilinForm K L).Nondegenerate := by
    intro v hv hv0
    by_contra hdeg
    obtain ⟨d, hd⟩ := (not_nondegenerate_skewForm_iff_norm_mem_range hσ ((j : L) * v)).mp hdeg
    obtain ⟨c, hc⟩ := hV₀_norm v hv
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [map_zero] at hc
      have hnv : (Algebra.norm (fixedSubfield K L σ 2) v : L) ≠ 0 := by
        rw [algebraMap_norm_fixedSubfield_two_eq_prod hσ heven v]
        exact Finset.prod_ne_zero_iff.mpr fun m _ ↦ (map_ne_zero _).mpr hv0
      exact hnv hc.symm
    have hnorm_j :
        (Algebra.norm (fixedSubfield K L σ 2) (j : L) : L) = algebraMap K L (d * c⁻¹) := by
      have hmul : (Algebra.norm (fixedSubfield K L σ 2) (j : L) : L) *
          (Algebra.norm (fixedSubfield K L σ 2) v : L) = algebraMap K L d := by
        change algebraMap (fixedSubfield K L σ 2) L (Algebra.norm (fixedSubfield K L σ 2) (j : L)) *
            algebraMap (fixedSubfield K L σ 2) L (Algebra.norm (fixedSubfield K L σ 2) v) =
          algebraMap K L d
        rw [← map_mul, ← map_mul]
        exact hd.symm
      rw [← hc] at hmul
      have hca : algebraMap K L c ≠ 0 := (map_ne_zero (algebraMap K L)).mpr hc0
      apply mul_right_cancel₀ hca
      rw [hmul, ← map_mul, mul_assoc, inv_mul_cancel₀ hc0, mul_one]
    have hj_deg := (not_nondegenerate_skewForm_iff_norm_mem_range hσ (j : L)).mpr
      ⟨d * c⁻¹, hnorm_j.symm⟩
    exact hj_deg hj_nd
  have hj_disj : ∀ v w : L, v ∈ fixedSubfield K L σ k → w ∈ fixedSubfield K L σ k →
      (j : L) * v = w → w = 0 := by
    intro v w hv hw heq
    by_contra hw0
    have hv0 : v ≠ 0 := by
      rintro rfl
      apply hw0
      rw [← heq, mul_zero]
    exact hV₀_deg w hw hw0 (heq ▸ hj_prod_nd v hv hv0)
  exact ⟨j, hV₀_deg, hV₀_rk, hj_prod_nd, hj_disj⟩

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

/-- **Odd half-degree decomposition of $A^1$ (repaired for $k \ge 3$)**: when $L / K$ is a cyclic
Galois extension of degree $n = 2k$ with $k \ge 3$ odd and $\mathrm{Gal}(L / K) = \langle \sigma
\rangle$, $A^1 = U \oplus V$ where $U$ is an $n$-subspace of dimension $k$ and $V$ is an
$(n - 2)$-subspace of dimension $k$. -/
theorem exists_constRank_decomp_of_finrank_eq_two_mul_odd {σ : L ≃ₐ[K] L}
    (hσ : ∀ τ : L ≃ₐ[K] L, τ ∈ Subgroup.zpowers σ)
    {k : ℕ} (hk_odd : Odd k) (hk_ge : 3 ≤ k) (hn : Module.finrank K L = 2 * k) :
    ∃ U V : Submodule K (LinearMap.BilinMap.altSubmodule K L K),
      U ⊔ V = skewSubspace K L σ ∧ Disjoint U V ∧
      Module.finrank K U = k ∧ IsConstRankSubspace (Module.finrank K L) U ∧
      Module.finrank K V = k ∧ IsConstRankSubspace (Module.finrank K L - 2) V := by
  have hord : orderOf σ = 2 * k := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hσ, IsGalois.card_aut_eq_finrank, hn]
  have hsq : σ ^ 2 ≠ 1 := by
    intro h
    have hdvd : orderOf σ ∣ 2 := orderOf_dvd_of_pow_eq_one h
    have hle : orderOf σ ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  obtain ⟨j, _, hV₀_rk, hj_nd, hj_disj⟩ :=
    exists_nondegenerate_unit_fixedSubfield hσ hk_odd hk_ge hn
  let V₀ : Submodule K L := (fixedSubfield K L σ k).toSubalgebra.toSubmodule
  have hV₀_fin : Module.finrank K V₀ = k := by
    change Module.finrank K (fixedSubfield K L σ k) = k
    exact finrank_fixedSubfield_of_dvd hσ (by omega) ⟨2, by rw [hn, mul_comm]⟩
  let U₀ : Submodule K L := V₀.map (LinearMap.mulLeft K (j : L))
  have hU₀_fin : Module.finrank K U₀ = k := by
    have hinj : Function.Injective (LinearMap.mulLeft K (j : L)) :=
      mul_right_injective₀ j.ne_zero
    rw [(Submodule.equivMapOfInjective (LinearMap.mulLeft K (j : L)) hinj V₀).symm.finrank_eq]
    exact hV₀_fin
  have hdisj₀ : Disjoint U₀ V₀ := by
    rw [disjoint_iff, Submodule.eq_bot_iff]
    rintro w ⟨⟨v, hv, rfl⟩, hwV⟩
    exact hj_disj v _ hv hwV rfl
  have hsup₀ : U₀ ⊔ V₀ = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq U₀ V₀
    rw [disjoint_iff.mp hdisj₀, finrank_bot, add_zero, hU₀_fin, hV₀_fin] at hadd
    omega
  let U : Submodule K (LinearMap.BilinMap.altSubmodule K L K) := U₀.map (skewFormMap K L σ)
  let V : Submodule K (LinearMap.BilinMap.altSubmodule K L K) := V₀.map (skewFormMap K L σ)
  have hφ_inj : Function.Injective (skewFormMap K L σ) := by
    rw [injective_iff_map_eq_zero]
    intro b hb
    exact (skewForm_eq_zero_iff_of_sq_ne_one hsq b).mp hb
  refine ⟨U, V, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Submodule.map_sup, hsup₀, Submodule.map_top, ← skewSubspace_def]
  · rw [disjoint_iff, Submodule.eq_bot_iff]
    rintro f ⟨⟨u, hu, rfl⟩, ⟨v, hv, heq⟩⟩
    have huv : u = v := hφ_inj heq.symm
    subst huv
    have hmem : u ∈ U₀ ⊓ V₀ := ⟨hu, hv⟩
    rw [disjoint_iff.mp hdisj₀, Submodule.mem_bot] at hmem
    rw [hmem, map_zero]
  · rw [(Submodule.equivMapOfInjective (skewFormMap K L σ) hφ_inj U₀).symm.finrank_eq, hU₀_fin]
  · rw [isConstRankSubspace_finrank_iff_nondegenerate]
    rintro f ⟨b, ⟨v, hv, rfl⟩, rfl⟩ hf0
    have hv0 : v ≠ 0 := by
      rintro rfl
      apply hf0
      change (skewFormMap K L σ) ((LinearMap.mulLeft K (j : L)) 0) = 0
      rw [map_zero, map_zero]
    exact hj_nd v hv hv0
  · rw [(Submodule.equivMapOfInjective (skewFormMap K L σ) hφ_inj V₀).symm.finrank_eq, hV₀_fin]
  · rintro f ⟨v, hvV, rfl⟩ hf0
    have hv0 : v ≠ 0 := by
      rintro rfl
      exact hf0 (map_zero (skewFormMap K L σ))
    exact hV₀_rk v hvV hv0

/-- Companion internal direct-sum formulation of the repaired odd half-degree decomposition of
$A^1$. -/
theorem exists_constRank_directSum_of_finrank_eq_two_mul_odd {σ : L ≃ₐ[K] L}
    (hσ : ∀ τ : L ≃ₐ[K] L, τ ∈ Subgroup.zpowers σ)
    {k : ℕ} (hk_odd : Odd k) (hk_ge : 3 ≤ k) (hn : Module.finrank K L = 2 * k) :
    ∃ U V : Submodule K (LinearMap.BilinMap.altSubmodule K L K),
      DirectSum.IsInternal (fun b : Bool ↦ (cond b U V).comap (skewSubspace K L σ).subtype) ∧
      U ⊔ V = skewSubspace K L σ ∧ Disjoint U V ∧
      Module.finrank K U = k ∧ IsConstRankSubspace (Module.finrank K L) U ∧
      Module.finrank K V = k ∧ IsConstRankSubspace (Module.finrank K L - 2) V := by
  obtain ⟨U, V, hsup, hdisj, hU_fin, hU_cr, hV_fin, hV_cr⟩ :=
    exists_constRank_decomp_of_finrank_eq_two_mul_odd hσ hk_odd hk_ge hn
  refine ⟨U, V, isInternal_bool_comap (le_sup_left.trans hsup.le)
    (le_sup_right.trans hsup.le) hsup hdisj, hsup, hdisj, hU_fin, hU_cr, hV_fin, hV_cr⟩

end TheoremARepaired

section CorollaryEvenModFourEqTwo

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

/-- **Decomposition of $A^i$ when $\mathrm{ord}(\sigma^i) \equiv 2 \pmod{4}$ and
$\mathrm{ord}(\sigma^i) \neq 2$**: $A^i = U \oplus V$ where $U$ is an $n$-subspace of
dimension $n/2$ and $V$ is an $(n - 2(n / \mathrm{ord}(\sigma^i)))$-subspace of dimension $n/2$. -/
theorem exists_constRank_decomp_of_orderOf_mod_four_eq_two {σ : L ≃ₐ[K] L}
    (heven : Even (Module.finrank K L)) (hσ : ∀ τ : L ≃ₐ[K] L, τ ∈ Subgroup.zpowers σ)
    {i : ℕ} (hmod : orderOf (σ ^ i) % 4 = 2) (hne2 : orderOf (σ ^ i) ≠ 2) :
    ∃ U V : Submodule K (LinearMap.BilinMap.altSubmodule K L K),
      U ⊔ V = skewSubspace K L (σ ^ i) ∧ Disjoint U V ∧
      Module.finrank K U = Module.finrank K L / 2 ∧
      IsConstRankSubspace (Module.finrank K L) U ∧
      Module.finrank K V = Module.finrank K L / 2 ∧
      IsConstRankSubspace (Module.finrank K L - 2 * (Module.finrank K L / orderOf (σ ^ i))) V := by
  have : FiniteDimensional (fixedSubfield K L σ i) L :=
    IntermediateField.finiteDimensional_right (fixedSubfield K L σ i)
  have : IsGalois (fixedSubfield K L σ i) L :=
    IntermediateField.isGalois_fixedField (Subgroup.zpowers (σ ^ i))
  let τ : L ≃ₐ[fixedSubfield K L σ i] L := (σ ^ i).toFixedFieldAlgEquiv
  have hτ : ∀ ρ : L ≃ₐ[fixedSubfield K L σ i] L, ρ ∈ Subgroup.zpowers τ := fun ρ ↦ by
    have htop : Subgroup.zpowers ((σ ^ i).toFixedFieldAlgEquiv) = ⊤ :=
      AlgEquiv.zpowers_toFixedFieldAlgEquiv_eq_top (σ ^ i)
    have hmem : (ρ : L ≃ₐ[IntermediateField.fixedField (Subgroup.zpowers (σ ^ i))] L) ∈
        Subgroup.zpowers ((σ ^ i).toFixedFieldAlgEquiv) := by
      rw [htop]
      exact Subgroup.mem_top _
    obtain ⟨z, hz⟩ := hmem
    exact ⟨z, AlgEquiv.ext fun x ↦ AlgEquiv.congr_fun hz x⟩
  let k : ℕ := orderOf (σ ^ i) / 2
  have hk_odd : Odd k := by rw [Nat.odd_iff]; omega
  have hk_ge : 3 ≤ k := by omega
  have hord_eq : orderOf (σ ^ i) = 2 * k := by omega
  have hfinF : Module.finrank (fixedSubfield K L σ i) L = 2 * k := by
    rw [finrank_fixedSubfield_top, hord_eq]
  obtain ⟨j, hj_deg, _, hj_nd, hj_disj⟩ :=
    exists_nondegenerate_unit_fixedSubfield hτ hk_odd hk_ge hfinF
  have hsq : (σ ^ i) ^ 2 ≠ 1 := by
    intro h
    have hdvd : orderOf (σ ^ i) ∣ 2 := orderOf_dvd_of_pow_eq_one h
    have hpos : 0 < orderOf (σ ^ i) := orderOf_pos _
    have hle : orderOf (σ ^ i) ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  let V₀ : Submodule (fixedSubfield K L σ i) L :=
    (fixedSubfield (fixedSubfield K L σ i) L τ k).toSubalgebra.toSubmodule
  have hV₀_fin : Module.finrank (fixedSubfield K L σ i) V₀ = k := by
    change Module.finrank (fixedSubfield K L σ i)
      (fixedSubfield (fixedSubfield K L σ i) L τ k) = k
    exact finrank_fixedSubfield_of_dvd hτ (by omega) ⟨2, by rw [hfinF, mul_comm]⟩
  let U₀ : Submodule (fixedSubfield K L σ i) L :=
    V₀.map (LinearMap.mulLeft (fixedSubfield K L σ i) (j : L))
  have hU₀_fin : Module.finrank (fixedSubfield K L σ i) U₀ = k := by
    have hinj : Function.Injective (LinearMap.mulLeft (fixedSubfield K L σ i) (j : L)) :=
      mul_right_injective₀ j.ne_zero
    rw [(Submodule.equivMapOfInjective _ hinj V₀).symm.finrank_eq]
    exact hV₀_fin
  have hdisj₀ : Disjoint U₀ V₀ := by
    rw [disjoint_iff, Submodule.eq_bot_iff]
    rintro w ⟨⟨v, hv, rfl⟩, hwV⟩
    exact hj_disj v _ hv hwV rfl
  have hsup₀ : U₀ ⊔ V₀ = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq U₀ V₀
    rw [disjoint_iff.mp hdisj₀, finrank_bot, add_zero, hU₀_fin, hV₀_fin] at hadd
    omega
  let UK : Submodule K L := U₀.restrictScalars K
  let VK : Submodule K L := V₀.restrictScalars K
  have hdisjK : Disjoint UK VK := by
    rw [disjoint_iff, Submodule.eq_bot_iff]
    intro x ⟨hxU, hxV⟩
    have hmem : x ∈ U₀ ⊓ V₀ := ⟨hxU, hxV⟩
    rwa [disjoint_iff.mp hdisj₀, Submodule.mem_bot] at hmem
  have hsupK : UK ⊔ VK = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ U₀ ⊔ V₀ := hsup₀.symm ▸ Submodule.mem_top
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
    exact Submodule.add_mem _ (Submodule.mem_sup_left hu) (Submodule.mem_sup_right hv)
  have hord_σ : orderOf σ = Module.finrank K L := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hσ, IsGalois.card_aut_eq_finrank]
  have hdvd_ord : orderOf (σ ^ i) ∣ Module.finrank K L :=
    hord_σ ▸ orderOf_pow_dvd i
  have hdim_eq : Module.finrank K (fixedSubfield K L σ i) * k = Module.finrank K L / 2 := by
    rw [finrank_fixedSubfield]
    apply Nat.mul_right_cancel two_pos
    rw [Nat.div_mul_cancel heven.two_dvd]
    calc (Module.finrank K L / orderOf (σ ^ i) * k) * 2
        = (Module.finrank K L / orderOf (σ ^ i)) * orderOf (σ ^ i) := by rw [hord_eq]; ring
      _ = Module.finrank K L := Nat.div_mul_cancel hdvd_ord
  have hUK_fin : Module.finrank K UK = Module.finrank K L / 2 := by
    have hmul : Module.finrank K UK =
        Module.finrank K (fixedSubfield K L σ i) *
          Module.finrank (fixedSubfield K L σ i) UK :=
      (Module.finrank_mul_finrank K (fixedSubfield K L σ i) UK).symm
    have hres : Module.finrank (fixedSubfield K L σ i) UK =
        Module.finrank (fixedSubfield K L σ i) U₀ :=
      (Submodule.restrictScalarsEquiv K (fixedSubfield K L σ i) L U₀).finrank_eq
    rw [hmul, hres, hU₀_fin, hdim_eq]
  have hVK_fin : Module.finrank K VK = Module.finrank K L / 2 := by
    have hmul : Module.finrank K VK =
        Module.finrank K (fixedSubfield K L σ i) *
          Module.finrank (fixedSubfield K L σ i) VK :=
      (Module.finrank_mul_finrank K (fixedSubfield K L σ i) VK).symm
    have hres : Module.finrank (fixedSubfield K L σ i) VK =
        Module.finrank (fixedSubfield K L σ i) V₀ :=
      (Submodule.restrictScalarsEquiv K (fixedSubfield K L σ i) L V₀).finrank_eq
    rw [hmul, hres, hV₀_fin, hdim_eq]
  let ψ := skewFormMap K L (σ ^ i)
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro b hb
    exact (skewForm_eq_zero_iff_of_sq_ne_one hsq b).mp hb
  refine ⟨UK.map ψ, VK.map ψ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Submodule.map_sup, hsupK, Submodule.map_top, ← skewSubspace_def]
  · rw [disjoint_iff, Submodule.eq_bot_iff]
    rintro f ⟨⟨u, hu, rfl⟩, ⟨v, hv, heq⟩⟩
    have huv : u = v := hψ_inj heq.symm
    subst huv
    have hmem : u ∈ UK ⊓ VK := ⟨hu, hv⟩
    rw [disjoint_iff.mp hdisjK, Submodule.mem_bot] at hmem
    rw [hmem, map_zero]
  · rw [(Submodule.equivMapOfInjective ψ hψ_inj UK).symm.finrank_eq, hUK_fin]
  · rw [isConstRankSubspace_finrank_iff_nondegenerate]
    rintro f ⟨b, ⟨v, hv, rfl⟩, rfl⟩ hf0
    have hv0 : v ≠ 0 := by
      rintro rfl
      apply hf0
      change ψ ((LinearMap.mulLeft (fixedSubfield K L σ i) (j : L)) 0) = 0
      rw [map_zero, map_zero]
    exact (nondegenerate_skewForm_iff_fixedSubfield σ i ((j : L) * v)).mpr (hj_nd v hv hv0)
  · rw [(Submodule.equivMapOfInjective ψ hψ_inj VK).symm.finrank_eq, hVK_fin]
  · rintro f ⟨v, hv, rfl⟩ hf0
    have hv0 : v ≠ 0 := by
      rintro rfl
      exact hf0 (map_zero ψ)
    have hdegK : ¬ (skewForm K L (σ ^ i) v : LinearMap.BilinForm K L).Nondegenerate :=
      fun h ↦ hj_deg v hv hv0 ((nondegenerate_skewForm_iff_fixedSubfield σ i v).mp h)
    have hrk := (bilinRank_skewForm_eq_sub_iff_not_nondegenerate (σ ^ i) hord_eq hv0).mpr hdegK
    have hdiv : Module.finrank K L / k = 2 * (Module.finrank K L / orderOf (σ ^ i)) := by
      obtain ⟨q, hq⟩ := hdvd_ord
      rw [hq, hord_eq]
      have h2q : (2 * k * q) / k = 2 * q := by
        rw [mul_assoc, mul_comm k q, ← mul_assoc, Nat.mul_div_cancel _ (by omega)]
      have hq' : (2 * k * q) / (2 * k) = q :=
        Nat.mul_div_cancel_left q (by omega)
      rw [h2q, hq']
    rwa [hdiv] at hrk

/-- Companion internal direct-sum formulation for the decomposition of $A^i$ when
$\mathrm{ord}(\sigma^i) \equiv 2 \pmod{4}$ and $\mathrm{ord}(\sigma^i) \neq 2$. -/
theorem exists_constRank_directSum_of_orderOf_mod_four_eq_two {σ : L ≃ₐ[K] L}
    (heven : Even (Module.finrank K L)) (hσ : ∀ τ : L ≃ₐ[K] L, τ ∈ Subgroup.zpowers σ)
    {i : ℕ} (hmod : orderOf (σ ^ i) % 4 = 2) (hne2 : orderOf (σ ^ i) ≠ 2) :
    ∃ U V : Submodule K (LinearMap.BilinMap.altSubmodule K L K),
      DirectSum.IsInternal (fun b : Bool ↦ (cond b U V).comap (skewSubspace K L (σ ^ i)).subtype) ∧
      U ⊔ V = skewSubspace K L (σ ^ i) ∧ Disjoint U V ∧
      Module.finrank K U = Module.finrank K L / 2 ∧
      IsConstRankSubspace (Module.finrank K L) U ∧
      Module.finrank K V = Module.finrank K L / 2 ∧
      IsConstRankSubspace (Module.finrank K L - 2 * (Module.finrank K L / orderOf (σ ^ i))) V := by
  obtain ⟨U, V, hsup, hdisj, hU_fin, hU_cr, hV_fin, hV_cr⟩ :=
    exists_constRank_decomp_of_orderOf_mod_four_eq_two heven hσ hmod hne2
  refine ⟨U, V, isInternal_bool_comap (le_sup_left.trans hsup.le)
    (le_sup_right.trans hsup.le) hsup hdisj, hsup, hdisj, hU_fin, hU_cr, hV_fin, hV_cr⟩

end CorollaryEvenModFourEqTwo

section CorollaryOddHalfDegreeFullDecomp

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

/-- **Full constant-rank decomposition of $\mathrm{Alt}_K(L)$ for $n = 2k$ ($k \ge 1$ odd)**:
whenever $L / K$ is cyclic of degree $2k$ with $k \ge 1$ odd and Galois generator $\sigma$,
$\mathrm{Alt}_K(L)$ decomposes as the internal direct sum of $B^1 = A^{\sigma^{n/2}}$ (an
$n$-subspace of dimension $n/2$), pairs $U_i \oplus V_i = A^{\sigma^i}$ for $1 \le i < n/2$ with
$\mathrm{ord}(\sigma^i)$ even (where $U_i$ is an $n$-subspace of dimension $n/2$ and $V_i$ is an
$(n - 2(n / \mathrm{ord}(\sigma^i)))$-subspace of dimension $n/2$), and $A^{\sigma^i}$ for
$1 \le i < n/2$ with $\mathrm{ord}(\sigma^i)$ odd (each an
$(n - n / \mathrm{ord}(\sigma^i))$-subspace of dimension $n$). -/
theorem odd_altSubmodule_directSum_isInternal {σ : L ≃ₐ[K] L}
    (hσ : ∀ τ : L ≃ₐ[K] L, τ ∈ Subgroup.zpowers σ)
    {k : ℕ} (hk : Odd k) (hn : Module.finrank K L = 2 * k) :
    ∃ U V : {i : Finset.Ico 1 (Module.finrank K L / 2) // Even (orderOf (σ ^ (i : ℕ)))} →
        Submodule K (LinearMap.BilinMap.altSubmodule K L K),
      DirectSum.IsInternal (Sum.elim
        (fun _ : Unit ↦ skewSubspace K L (σ ^ (Module.finrank K L / 2)))
        (Sum.elim
          (fun p : {i : Finset.Ico 1 (Module.finrank K L / 2) //
              Even (orderOf (σ ^ (i : ℕ)))} × Bool ↦
            cond p.2 (U p.1) (V p.1))
          (fun i : {i : Finset.Ico 1 (Module.finrank K L / 2) //
              Odd (orderOf (σ ^ (i : ℕ)))} ↦
            skewSubspace K L (σ ^ ((i : Finset.Ico 1 (Module.finrank K L / 2)) : ℕ))))) ∧
      (Module.finrank K (skewSubspace K L (σ ^ (Module.finrank K L / 2))) =
          Module.finrank K L / 2 ∧
        IsConstRankSubspace (Module.finrank K L)
          (skewSubspace K L (σ ^ (Module.finrank K L / 2)))) ∧
      (∀ i : {i : Finset.Ico 1 (Module.finrank K L / 2) // Even (orderOf (σ ^ (i : ℕ)))},
        U i ⊔ V i = skewSubspace K L
            (σ ^ ((i : Finset.Ico 1 (Module.finrank K L / 2)) : ℕ)) ∧
          Disjoint (U i) (V i) ∧
          Module.finrank K (U i) = Module.finrank K L / 2 ∧
          IsConstRankSubspace (Module.finrank K L) (U i) ∧
          Module.finrank K (V i) = Module.finrank K L / 2 ∧
          IsConstRankSubspace
            (Module.finrank K L -
              2 * (Module.finrank K L /
                orderOf (σ ^ ((i : Finset.Ico 1 (Module.finrank K L / 2)) : ℕ))))
            (V i)) ∧
      (∀ i : {i : Finset.Ico 1 (Module.finrank K L / 2) // Odd (orderOf (σ ^ (i : ℕ)))},
        Module.finrank K
            (skewSubspace K L (σ ^ ((i : Finset.Ico 1 (Module.finrank K L / 2)) : ℕ))) =
          Module.finrank K L ∧
        IsConstRankSubspace
          (Module.finrank K L -
            Module.finrank K L /
              orderOf (σ ^ ((i : Finset.Ico 1 (Module.finrank K L / 2)) : ℕ)))
          (skewSubspace K L (σ ^ ((i : Finset.Ico 1 (Module.finrank K L / 2)) : ℕ)))) := by
  classical
  have heven : Even (Module.finrank K L) := ⟨k, by rw [hn, two_mul]⟩
  obtain ⟨hdec_cyc, hB_props, hA_props⟩ := cyclic_even_directSum_isInternal σ hσ heven
  have hex_even : ∀ i : {i : Finset.Ico 1 (Module.finrank K L / 2) //
      Even (orderOf (σ ^ (i : ℕ)))},
      ∃ Uᵢ Vᵢ : Submodule K (LinearMap.BilinMap.altSubmodule K L K),
        Uᵢ ⊔ Vᵢ = skewSubspace K L (σ ^ (i.1 : ℕ)) ∧ Disjoint Uᵢ Vᵢ ∧
        Module.finrank K Uᵢ = Module.finrank K L / 2 ∧
        IsConstRankSubspace (Module.finrank K L) Uᵢ ∧
        Module.finrank K Vᵢ = Module.finrank K L / 2 ∧
        IsConstRankSubspace
          (Module.finrank K L - 2 * (Module.finrank K L / orderOf (σ ^ (i.1 : ℕ)))) Vᵢ := by
    intro i
    have hsq : (σ ^ (i.1 : ℕ)) ^ 2 ≠ 1 := (hA_props i.1).1
    have hne2 : orderOf (σ ^ (i.1 : ℕ)) ≠ 2 := by
      intro h2
      have hp := pow_orderOf_eq_one (σ ^ (i.1 : ℕ))
      rw [h2] at hp
      exact hsq hp
    have hcard_eq : Fintype.card (L ≃ₐ[K] L) = 2 * k := by
      rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, hn]
    have hnot4 : ¬ (4 ∣ orderOf (σ ^ (i.1 : ℕ))) := by
      intro h4
      have hdvd_card : orderOf (σ ^ (i.1 : ℕ)) ∣ Fintype.card (L ≃ₐ[K] L) := orderOf_dvd_card
      rw [hcard_eq] at hdvd_card
      have h4n : 4 ∣ 2 * k := dvd_trans h4 hdvd_card
      obtain ⟨m, hm⟩ := h4n
      have hev_k : Even k := ⟨m, by omega⟩
      exact (Nat.not_odd_iff_even.mpr hev_k) hk
    have hmod : orderOf (σ ^ (i.1 : ℕ)) % 4 = 2 := by
      obtain ⟨r, hr⟩ := i.2
      omega
    exact exists_constRank_decomp_of_orderOf_mod_four_eq_two heven hσ hmod hne2
  choose U V hUV using hex_even
  let F := Sum.elim
    (fun _ : Unit ↦ skewSubspace K L (σ ^ (Module.finrank K L / 2)))
    (Sum.elim
      (fun p : {i : Finset.Ico 1 (Module.finrank K L / 2) //
          Even (orderOf (σ ^ (i : ℕ)))} × Bool ↦
        cond p.2 (U p.1) (V p.1))
      (fun i : {i : Finset.Ico 1 (Module.finrank K L / 2) //
          Odd (orderOf (σ ^ (i : ℕ)))} ↦
        skewSubspace K L (σ ^ ((i : Finset.Ico 1 (Module.finrank K L / 2)) : ℕ))))
  let G := Sum.elim
    (fun _ : Unit ↦ skewSubspace K L (σ ^ (Module.finrank K L / 2)))
    (fun i : Finset.Ico 1 (Module.finrank K L / 2) ↦ skewSubspace K L (σ ^ (i : ℕ)))
  let π : (Unit ⊕
      ({i : Finset.Ico 1 (Module.finrank K L / 2) // Even (orderOf (σ ^ (i : ℕ)))} × Bool) ⊕
      {i : Finset.Ico 1 (Module.finrank K L / 2) // Odd (orderOf (σ ^ (i : ℕ)))}) →
      Unit ⊕ Finset.Ico 1 (Module.finrank K L / 2) := fun
    | Sum.inl () => Sum.inl ()
    | Sum.inr (Sum.inl p) => Sum.inr p.1.1
    | Sum.inr (Sum.inr i) => Sum.inr i.1
  have hF_le : ∀ x, F x ≤ G (π x) := by
    rintro (_ | ⟨⟨i, b⟩ | i⟩)
    · exact le_rfl
    · cases b
      · exact le_sup_right.trans (hUV i).1.le
      · exact le_sup_left.trans (hUV i).1.le
    · exact le_rfl
  have hind : iSupIndep F := by
    rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
    intro s f hf hsum x hx
    let g : (Unit ⊕ Finset.Ico 1 (Module.finrank K L / 2)) →
        LinearMap.BilinMap.altSubmodule K L K :=
      fun a ↦ ∑ y ∈ s.filter (fun y ↦ π y = a), f y
    have hg_mem : ∀ a ∈ s.image π, g a ∈ G a := by
      intro a _
      refine Submodule.sum_mem (G a) fun y hy ↦ ?_
      rw [Finset.mem_filter] at hy
      exact hy.2 ▸ hF_le y (hf y hy.1)
    have hg_sum : ∑ a ∈ s.image π, g a = 0 := by
      rw [Finset.sum_fiberwise_of_maps_to (fun y hy ↦ Finset.mem_image_of_mem π hy) f, hsum]
    have hg_zero : ∀ a ∈ s.image π, g a = 0 :=
      (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp hdec_cyc.submodule_iSupIndep
        (s.image π) g hg_mem hg_sum
    have hx_img : π x ∈ s.image π := Finset.mem_image_of_mem π hx
    have hg_x := hg_zero (π x) hx_img
    rcases x with _ | ⟨⟨i, b⟩ | i⟩
    · have hfilt : s.filter (fun y ↦ π y = Sum.inl ()) = {Sum.inl ()} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hy⟩
          rcases y with _ | ⟨⟨_, _⟩ | _⟩ <;> simp [π] at hy ⊢
        · rintro rfl
          exact ⟨hx, rfl⟩
      dsimp only [g, π] at hg_x
      rw [hfilt, Finset.sum_singleton] at hg_x
      exact hg_x
    · let xT : Unit ⊕
          ({i : Finset.Ico 1 (Module.finrank K L / 2) // Even (orderOf (σ ^ (i : ℕ)))} × Bool) ⊕
          {i : Finset.Ico 1 (Module.finrank K L / 2) // Odd (orderOf (σ ^ (i : ℕ)))} :=
        Sum.inr (Sum.inl (i, true))
      let xF : Unit ⊕
          ({i : Finset.Ico 1 (Module.finrank K L / 2) // Even (orderOf (σ ^ (i : ℕ)))} × Bool) ⊕
          {i : Finset.Ico 1 (Module.finrank K L / 2) // Odd (orderOf (σ ^ (i : ℕ)))} :=
        Sum.inr (Sum.inl (i, false))
      have hxTF : xT ≠ xF := by simp [xT, xF]
      have hfilt : s.filter (fun y ↦ π y = Sum.inr i.1) =
          ({xT, xF} : Finset _).filter (fun y ↦ y ∈ s) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hys, hy⟩
          refine ⟨?_, hys⟩
          rcases y with _ | ⟨⟨i', b'⟩ | j⟩
          · simp [π] at hy
          · simp only [π, Sum.inr.injEq] at hy
            have hii : i' = i := Subtype.ext hy
            subst hii
            cases b'
            · exact Or.inr rfl
            · exact Or.inl rfl
          · simp only [π, Sum.inr.injEq] at hy
            exfalso
            exact Nat.not_odd_iff_even.mpr i.2 (hy ▸ j.2)
        · rintro ⟨rfl | rfl, hys⟩ <;> exact ⟨hys, rfl⟩
      let u : LinearMap.BilinMap.altSubmodule K L K := if xT ∈ s then f xT else 0
      let v : LinearMap.BilinMap.altSubmodule K L K := if xF ∈ s then f xF else 0
      have hsum_uv : g (Sum.inr i.1) = u + v := by
        dsimp only [g, π]
        rw [hfilt, Finset.sum_filter, Finset.sum_pair hxTF]
        by_cases hxT : xT ∈ s <;> by_cases hxF : xF ∈ s <;> simp [u, v, hxT, hxF]
      have hu_mem : u ∈ U i := by
        by_cases hxT : xT ∈ s
        · have hxT_mem : f xT ∈ U i := hf xT hxT
          simpa [u, hxT] using hxT_mem
        · simp [u, hxT]
      have hv_mem : v ∈ V i := by
        by_cases hxF : xF ∈ s
        · have hxF_mem : f xF ∈ V i := hf xF hxF
          simpa [v, hxF] using hxF_mem
        · simp [v, hxF]
      have huv0 : u + v = 0 := hsum_uv.symm.trans hg_x
      have hu_eq : u = -v := eq_neg_of_add_eq_zero_left huv0
      have hu0 : u = 0 := by
        have hmem : u ∈ U i ⊓ V i := ⟨hu_mem, hu_eq ▸ (V i).neg_mem hv_mem⟩
        rwa [disjoint_iff.mp (hUV i).2.1, Submodule.mem_bot] at hmem
      have hv0 : v = 0 := by simpa [hu0] using huv0
      cases b
      · simpa [v, xF, hx] using hv0
      · simpa [u, xT, hx] using hu0
    · have hfilt : s.filter (fun y ↦ π y = Sum.inr i.1) = {Sum.inr (Sum.inr i)} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hy⟩
          rcases y with _ | ⟨⟨i', _⟩ | j⟩
          · simp [π] at hy
          · simp only [π, Sum.inr.injEq] at hy
            exfalso
            exact Nat.not_odd_iff_even.mpr i'.2 (hy.symm ▸ i.2)
          · simp only [π, Sum.inr.injEq] at hy
            exact congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext hy)
        · rintro rfl
          exact ⟨hx, rfl⟩
      dsimp only [g, π] at hg_x
      rw [hfilt, Finset.sum_singleton] at hg_x
      exact hg_x
  have htop : ⨆ x, F x = ⊤ := by
    rw [← hdec_cyc.submodule_iSup_eq_top]
    refine le_antisymm ?_ ?_
    · refine iSup_le fun x ↦ (hF_le x).trans (le_iSup G (π x))
    · refine iSup_le ?_
      rintro (_ | j)
      · exact le_iSup F (Sum.inl ())
      · rcases Nat.even_or_odd (orderOf (σ ^ (j : ℕ))) with hj | hj
        · have hle : skewSubspace K L (σ ^ (j : ℕ)) = U ⟨j, hj⟩ ⊔ V ⟨j, hj⟩ :=
            (hUV ⟨j, hj⟩).1.symm
          rw [Sum.elim_inr, hle]
          exact sup_le (le_iSup F (Sum.inr (Sum.inl (⟨j, hj⟩, true))))
            (le_iSup F (Sum.inr (Sum.inl (⟨j, hj⟩, false))))
        · exact le_iSup F (Sum.inr (Sum.inr ⟨j, hj⟩))
  refine ⟨U, V, DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind htop,
    hB_props, fun i ↦ hUV i, fun i ↦ ?_⟩
  exact ⟨(hA_props i.1).2.1, (hA_props i.1).2.2 i.2⟩

end CorollaryOddHalfDegreeFullDecomp

end Papers.arxiv_2310_03340
