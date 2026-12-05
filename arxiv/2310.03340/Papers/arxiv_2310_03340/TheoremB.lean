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

public import Mathlib.NumberTheory.NumberField.Basic
public import Papers.arxiv_2310_03340.CyclicEigenspaces
public import Papers.arxiv_2310_03340.TheoremA

import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.NumberTheory.LSeries.PrimesInAP
import TauCeti.Algebra.Polynomial.SpecificDegree
import TauCeti.NumberTheory.NumberField.Cyclotomic.Compositum

/-!
# Theorem B, Corollaries 4.4–4.5, and Remarks 4.3, 4.6

This module formalizes Subsection 4.2 (and Remark 4.3) of Ashish Gupta and Sugata Mandal,
*Constant rank subspaces of alternating bilinear forms from Galois Theory* (`arXiv:2310.03340v1`).

## Main declarations

* `Papers.«arxiv-2310.03340».HasSkewSubspaceConstRankDecomp`
* `Papers.«arxiv-2310.03340».HasSkewSubspacePowConstRankDecomp`
* `Papers.«arxiv-2310.03340».HasAltConstRankDecomp`
* `Papers.«arxiv-2310.03340».exists_constRank_half_subspace_of_even_orderOf`
* `Papers.«arxiv-2310.03340».skewSubspace_decomp_of_not_isSquare_neg_one`
* `Papers.«arxiv-2310.03340».skewSubspace_pow_decomp_of_not_isSquare_neg_one`
* `Papers.«arxiv-2310.03340».not_exists_compiled_corollary44_decomp_of_finrank_eq_eight`
* `Papers.«arxiv-2310.03340».altSubmodule_decomp_of_not_isSquare_neg_one`
* `Papers.«arxiv-2310.03340».irreducible_X_pow_four_add_one_iff`
* `Papers.«arxiv-2310.03340».skewSubspace_decomp_of_irreducible_X_pow_four_add_one`
* `Papers.«arxiv-2310.03340».irreducible_X_pow_four_add_one_of_odd_finrank`
* `Papers.«arxiv-2310.03340».skewSubspace_pow_decomp_of_irreducible_X_pow_four_add_one`
* `Papers.«arxiv-2310.03340».altSubmodule_decomp_of_irreducible_X_pow_four_add_one`
* `Papers.«arxiv-2310.03340».exists_cyclic_galois_not_isSquare_neg_one_of_numberField`
* `Papers.«arxiv-2310.03340».exists_cyclic_skewSubspace_decomp_of_numberField`
* `Papers.«arxiv-2310.03340».exists_cyclic_eight_over_rat_not_compiled_corollary44`

## Source correspondence

* Section 4.1 (`\label{n-subs-exists-in}`):
  `exists_constRank_half_subspace_of_even_orderOf`.
* Section 4.2 (`\eqref{decmpsn A1 algebraic}`, `\label{decmpsn Ai algebraic}`,
  `\label{algebraic dcmpsn Alt L}`, `\label{theorem B rema}`):
  `skewSubspace_decomp_of_not_isSquare_neg_one`, `skewSubspace_pow_decomp_of_not_isSquare_neg_one`,
  `not_exists_compiled_corollary44_decomp_of_finrank_eq_eight`,
  `exists_cyclic_eight_over_rat_not_compiled_corollary44`,
  `altSubmodule_decomp_of_not_isSquare_neg_one`, `irreducible_X_pow_four_add_one_iff`,
  `skewSubspace_decomp_of_irreducible_X_pow_four_add_one`,
  `irreducible_X_pow_four_add_one_of_odd_finrank`,
  `skewSubspace_pow_decomp_of_irreducible_X_pow_four_add_one`,
  `altSubmodule_decomp_of_irreducible_X_pow_four_add_one`,
  `exists_cyclic_galois_not_isSquare_neg_one_of_numberField`,
  `exists_cyclic_skewSubspace_decomp_of_numberField`.
  Note on Remark 4.6 Part 2 (`\label{theorem B rema}`): Remark 4.6 proves the $A^1$ decomposition
  for arbitrary cyclic $L / K$ of degree $n = 2^\alpha k$ when $X^4 + 1 \in K[X]$ is irreducible
  via $[L_2 : K] = 2$. Extending to $A^i$ ($\mathrm{ord}(\sigma^i) = 2^\beta k'$, $\beta \ge 2$)
  uses `Irreducible (X ^ 4 + 1 : L_i[X])` over $L_i = L^{\langle \sigma^i \rangle}$ (automatic
  when $[L_i : K]$ is odd, e.g., $n = 4 k$ with $k$ odd).

## Formalization notes

* Compiled Corollary 4.3 (`\label{decmpsn Ai algebraic}` in `arXiv:2310.03340v1`) writes
  dimension $n / 2^i$ for $\mathcal{E}_k^i$ ($1 \le k \le \beta - 1$, conflating the summand index
  $k$ with the automorphism exponent $i$) and rank $n - 2$ for $\mathcal{V}_j^i$ ($1 \le j \le 2$).
  When $\mathrm{ord}(\sigma^i) < n$ (for instance $n = 8$, $i = 2$, $\mathrm{ord}(\sigma^2) = 4$),
  transferred eigenspaces have dimension $n / 2^r$ ($1 \le r \le \beta - 1$) and degenerate rank
  $n - 2(n / \mathrm{ord}(\sigma^i))$ rather than $n - 2$.
-/

public section

namespace Papers.arxiv_2310_03340

open scoped Polynomial

/-- Internal direct-sum decomposition `\eqref{decmpsn A1 algebraic}` of
$A^1 = \mathrm{skewSubspace}\;K\;L\;\sigma$ into $(n - 2)$-subspaces $\mathcal{V}_1, \mathcal{V}_2$
of dimension $k$ and $n$-subspaces $\mathcal{E}_r$ of dimension $n / 2^r$
($1 \le r \le \alpha - 1$). -/
abbrev HasSkewSubspaceConstRankDecomp (K L : Type*) [Field K] [Field L] [Algebra K L]
    (σ : L ≃ₐ[K] L) (α k : ℕ) : Prop :=
  ∃ (V₁ V₂ : Submodule K (LinearMap.BilinMap.altSubmodule K L K))
    (E : Finset.Icc 1 (α - 1) → Submodule K (LinearMap.BilinMap.altSubmodule K L K)),
    V₁ ≤ skewSubspace K L σ ∧ V₂ ≤ skewSubspace K L σ ∧ (∀ r, E r ≤ skewSubspace K L σ) ∧
    DirectSum.IsInternal (Sum.elim
      (fun b : Bool ↦ (cond b V₁ V₂).comap (skewSubspace K L σ).subtype)
      (fun r : Finset.Icc 1 (α - 1) ↦ (E r).comap (skewSubspace K L σ).subtype)) ∧
    Module.finrank K V₁ = k ∧ IsConstRankSubspace (Module.finrank K L - 2) V₁ ∧
    Module.finrank K V₂ = k ∧ IsConstRankSubspace (Module.finrank K L - 2) V₂ ∧
    (∀ r : Finset.Icc 1 (α - 1), Module.finrank K (E r) = Module.finrank K L / 2 ^ (r : ℕ) ∧
      IsConstRankSubspace (Module.finrank K L) (E r))

/-- Repaired Corollary 4.4 (`\label{decmpsn Ai algebraic}`) internal direct-sum decomposition of
$A^i = \mathrm{skewSubspace}\;K\;L\;(\sigma^i)$ when $\mathrm{ord}(\sigma^i) = 2^\beta k'$. -/
abbrev HasSkewSubspacePowConstRankDecomp (K L : Type*) [Field K] [Field L] [Algebra K L]
    (σ : L ≃ₐ[K] L) (i β k' : ℕ) : Prop :=
  ∃ (V₁ V₂ : Submodule K (LinearMap.BilinMap.altSubmodule K L K))
    (E : Finset.Icc 1 (β - 1) → Submodule K (LinearMap.BilinMap.altSubmodule K L K)),
    V₁ ≤ skewSubspace K L (σ ^ i) ∧ V₂ ≤ skewSubspace K L (σ ^ i) ∧
    (∀ r, E r ≤ skewSubspace K L (σ ^ i)) ∧
    DirectSum.IsInternal (Sum.elim
      (fun b : Bool ↦ (cond b V₁ V₂).comap (skewSubspace K L (σ ^ i)).subtype)
      (fun r : Finset.Icc 1 (β - 1) ↦ (E r).comap (skewSubspace K L (σ ^ i)).subtype)) ∧
    Module.finrank K V₁ = k' * (Module.finrank K L / orderOf (σ ^ i)) ∧
    Module.finrank K V₁ = Module.finrank K L / 2 ^ β ∧
    IsConstRankSubspace (Module.finrank K L - 2 * (Module.finrank K L / orderOf (σ ^ i))) V₁ ∧
    Module.finrank K V₂ = k' * (Module.finrank K L / orderOf (σ ^ i)) ∧
    Module.finrank K V₂ = Module.finrank K L / 2 ^ β ∧
    IsConstRankSubspace (Module.finrank K L - 2 * (Module.finrank K L / orderOf (σ ^ i))) V₂ ∧
    (∀ r : Finset.Icc 1 (β - 1), Module.finrank K (E r) = Module.finrank K L / 2 ^ (r : ℕ) ∧
      IsConstRankSubspace (Module.finrank K L) (E r))

/-- Full Corollary 4.5 (`\label{algebraic dcmpsn Alt L}`) internal direct-sum decomposition of
$\mathrm{Alt}_K(L)$ into constant-rank subspaces (`iSupIndep` and spanning `⊤`). -/
abbrev HasAltConstRankDecomp (K L : Type*) [Field K] [Field L] [Algebra K L]
    (σ : L ≃ₐ[K] L) : Prop :=
  ∃ (U V : {i : Finset.Ico 1 (Module.finrank K L / 2) // orderOf (σ ^ (i : ℕ)) % 4 = 2} →
        Submodule K (LinearMap.BilinMap.altSubmodule K L K))
    (V₁ V₂ : {i : Finset.Ico 1 (Module.finrank K L / 2) // 4 ∣ orderOf (σ ^ (i : ℕ))} →
        Submodule K (LinearMap.BilinMap.altSubmodule K L K))
    (E : (i : {i : Finset.Ico 1 (Module.finrank K L / 2) // 4 ∣ orderOf (σ ^ (i : ℕ))}) →
        Finset.Icc 1 ((orderOf (σ ^ (i.1 : ℕ))).factorization 2 - 1) →
        Submodule K (LinearMap.BilinMap.altSubmodule K L K)),
    (iSupIndep (Sum.elim
      (fun _ : Unit ↦ skewSubspace K L (σ ^ (Module.finrank K L / 2)))
      (Sum.elim
        (fun p : {i : Finset.Ico 1 (Module.finrank K L / 2) //
            orderOf (σ ^ (i : ℕ)) % 4 = 2} × Bool ↦ cond p.2 (U p.1) (V p.1))
        (Sum.elim
          (fun i : {i : Finset.Ico 1 (Module.finrank K L / 2) //
              Odd (orderOf (σ ^ (i : ℕ)))} ↦ skewSubspace K L (σ ^ (i.1 : ℕ)))
          (fun q : (Σ i : {i : Finset.Ico 1 (Module.finrank K L / 2) //
              4 ∣ orderOf (σ ^ (i : ℕ))},
              Bool ⊕ Finset.Icc 1 ((orderOf (σ ^ (i.1 : ℕ))).factorization 2 - 1)) ↦
            Sum.elim (fun b : Bool ↦ cond b (V₁ q.1) (V₂ q.1)) (E q.1) q.2)))) ∧
      ⨆ x, Sum.elim
        (fun _ : Unit ↦ skewSubspace K L (σ ^ (Module.finrank K L / 2)))
        (Sum.elim
          (fun p : {i : Finset.Ico 1 (Module.finrank K L / 2) //
              orderOf (σ ^ (i : ℕ)) % 4 = 2} × Bool ↦ cond p.2 (U p.1) (V p.1))
          (Sum.elim
            (fun i : {i : Finset.Ico 1 (Module.finrank K L / 2) //
                Odd (orderOf (σ ^ (i : ℕ)))} ↦ skewSubspace K L (σ ^ (i.1 : ℕ)))
            (fun q : (Σ i : {i : Finset.Ico 1 (Module.finrank K L / 2) //
                4 ∣ orderOf (σ ^ (i : ℕ))},
                Bool ⊕ Finset.Icc 1 ((orderOf (σ ^ (i.1 : ℕ))).factorization 2 - 1)) ↦
              Sum.elim (fun b : Bool ↦ cond b (V₁ q.1) (V₂ q.1)) (E q.1) q.2))) x = ⊤) ∧
    (Module.finrank K (skewSubspace K L (σ ^ (Module.finrank K L / 2))) =
        Module.finrank K L / 2 ∧
      IsConstRankSubspace (Module.finrank K L)
        (skewSubspace K L (σ ^ (Module.finrank K L / 2)))) ∧
    (∀ i, U i ⊔ V i = skewSubspace K L (σ ^ (i.1 : ℕ)) ∧ Disjoint (U i) (V i) ∧
      Module.finrank K (U i) = Module.finrank K L / 2 ∧
      IsConstRankSubspace (Module.finrank K L) (U i) ∧
      Module.finrank K (V i) = Module.finrank K L / 2 ∧
      IsConstRankSubspace
        (Module.finrank K L - 2 * (Module.finrank K L / orderOf (σ ^ (i.1 : ℕ)))) (V i)) ∧
    (∀ i : {i : Finset.Ico 1 (Module.finrank K L / 2) // Odd (orderOf (σ ^ (i : ℕ)))},
      Module.finrank K (skewSubspace K L (σ ^ (i.1 : ℕ))) = Module.finrank K L ∧
      IsConstRankSubspace
        (Module.finrank K L - Module.finrank K L / orderOf (σ ^ (i.1 : ℕ)))
        (skewSubspace K L (σ ^ (i.1 : ℕ)))) ∧
    (∀ i, V₁ i ≤ skewSubspace K L (σ ^ (i.1 : ℕ)) ∧
      V₂ i ≤ skewSubspace K L (σ ^ (i.1 : ℕ)) ∧
      (∀ r, E i r ≤ skewSubspace K L (σ ^ (i.1 : ℕ))) ∧
      DirectSum.IsInternal (Sum.elim
        (fun b : Bool ↦ (cond b (V₁ i) (V₂ i)).comap (skewSubspace K L (σ ^ (i.1 : ℕ))).subtype)
        (fun r : Finset.Icc 1 ((orderOf (σ ^ (i.1 : ℕ))).factorization 2 - 1) ↦
          (E i r).comap (skewSubspace K L (σ ^ (i.1 : ℕ))).subtype)) ∧
      Module.finrank K (V₁ i) =
        Module.finrank K L / 2 ^ ((orderOf (σ ^ (i.1 : ℕ))).factorization 2) ∧
      IsConstRankSubspace
        (Module.finrank K L - 2 * (Module.finrank K L / orderOf (σ ^ (i.1 : ℕ)))) (V₁ i) ∧
      Module.finrank K (V₂ i) =
        Module.finrank K L / 2 ^ ((orderOf (σ ^ (i.1 : ℕ))).factorization 2) ∧
      IsConstRankSubspace
        (Module.finrank K L - 2 * (Module.finrank K L / orderOf (σ ^ (i.1 : ℕ)))) (V₂ i) ∧
      (∀ r, Module.finrank K (E i r) = Module.finrank K L / 2 ^ (r : ℕ) ∧
        IsConstRankSubspace (Module.finrank K L) (E i r)))

section Helpers

private lemma finrank_le_of_isInternal_bool_unit {K N : Type*} [Field K] [AddCommGroup N]
    [Module K N] (S : Submodule K N) [FiniteDimensional K S] {W V₁ V₂ E₁ : Submodule K S}
    (hdec : DirectSum.IsInternal (Sum.elim
      (fun b : Bool ↦ (cond b V₁ V₂).comap W.subtype)
      (fun _ : Finset.Icc 1 (2 - 1) ↦ E₁.comap W.subtype))) :
    Module.finrank K W ≤ Module.finrank K V₁ + Module.finrank K V₂ + Module.finrank K E₁ := by
  have hsup : W ≤ (V₁ ⊔ V₂) ⊔ E₁ := fun f hf ↦ by
    have hw : (⟨f, hf⟩ : W) ∈ ⨆ x : Bool ⊕ Finset.Icc 1 (2 - 1), Sum.elim
        (fun b : Bool ↦ (cond b V₁ V₂).comap W.subtype)
        (fun _ : Finset.Icc 1 (2 - 1) ↦ E₁.comap W.subtype) x :=
      hdec.submodule_iSup_eq_top.symm ▸ Submodule.mem_top
    have hrec : ∀ w : W, w ∈ ⨆ x : Bool ⊕ Finset.Icc 1 (2 - 1), Sum.elim
          (fun b : Bool ↦ (cond b V₁ V₂).comap W.subtype)
          (fun _ : Finset.Icc 1 (2 - 1) ↦ E₁.comap W.subtype) x →
        (w : S) ∈ (V₁ ⊔ V₂) ⊔ E₁ := fun w hw' ↦ by
      induction hw' using Submodule.iSup_induction' with
      | mem x _ hy =>
        rcases x with (_ | _) | _
        · exact Submodule.mem_sup_left (Submodule.mem_sup_right hy)
        · exact Submodule.mem_sup_left (Submodule.mem_sup_left hy)
        · exact Submodule.mem_sup_right hy
      | zero => exact Submodule.zero_mem _
      | add _ _ _ _ ih1 ih2 => exact Submodule.add_mem _ ih1 ih2
    exact hrec ⟨f, hf⟩ hw
  have h1 := Submodule.finrank_mono hsup
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq (V₁ ⊔ V₂) E₁
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq V₁ V₂
  omega

private lemma isInternal_refine_of_fiberwise {K N ι J : Type*} [Field K] [AddCommGroup N]
    [Module K N] (S : Submodule K N) {G : ι → Submodule K S} {F : J → Submodule K S} (π : J → ι)
    (hG : iSupIndep G) (hGtop : ⨆ a, G a = ⊤) (hF_le : ∀ x : J, F x ≤ G (π x))
    (hfib_ind : ∀ a : ι, iSupIndep (fun y : {x : J // π x = a} ↦ F y.1))
    (hfib_sup : ∀ a : ι, G a ≤ ⨆ y : {x : J // π x = a}, F y.1) :
    iSupIndep F ∧ ⨆ x, F x = ⊤ := by
  classical
  refine ⟨?_, ?_⟩
  · rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
    intro s f hf hsum x hx
    let g : ι → S := fun a ↦ ∑ y ∈ s.filter (fun y ↦ π y = a), f y
    have hg_mem : ∀ a ∈ s.image π, g a ∈ G a := fun a _ ↦
      Submodule.sum_mem (G a) fun y hy ↦ (Finset.mem_filter.mp hy).2 ▸ hF_le y
        (hf y (Finset.mem_filter.mp hy).1)
    have hg_sum : ∑ a ∈ s.image π, g a = 0 := by
      rw [Finset.sum_fiberwise_of_maps_to (fun y hy ↦ Finset.mem_image_of_mem π hy) f, hsum]
    have hg_x := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero G).mp hG
      (s.image π) g hg_mem hg_sum (π x) (Finset.mem_image_of_mem π hx)
    let sf : Finset {y : J // π y = π x} :=
      (s.filter (fun y ↦ π y = π x)).subtype (fun y ↦ π y = π x)
    have hsf_sum : ∑ z ∈ sf, f z.1 = 0 := by
      rw [Finset.sum_subtype_eq_sum_filter]; simpa [g, Finset.filter_filter] using hg_x
    have hsf_mem : ∀ z ∈ sf, f z.1 ∈ F z.1 := fun z hz ↦
      hf z.1 (Finset.mem_filter.mp (Finset.mem_subtype.mp hz)).1
    exact (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp (hfib_ind (π x)) sf (fun z ↦ f z.1)
      hsf_mem hsf_sum ⟨x, rfl⟩ (Finset.mem_subtype.mpr (Finset.mem_filter.mpr ⟨hx, rfl⟩))
  · rw [← hGtop]
    exact le_antisymm (iSup_le fun x ↦ (hF_le x).trans (le_iSup G (π x)))
      (iSup_le fun a ↦ (hfib_sup a).trans (iSup_le fun y ↦ le_iSup F y.1))

private lemma iSupIndep_of_comap_subtype {K N κ : Type*} [Field K] [AddCommGroup N] [Module K N]
    (S : Submodule K N) {W : Submodule K S} {fam : κ → Submodule K S}
    (hind : iSupIndep (fun z : κ ↦ (fam z).comap W.subtype)) (hle : ∀ z, fam z ≤ W) :
    iSupIndep fam := by
  classical
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s f hf hsum z hz
  let fW : κ → W := fun y ↦ if hy : y ∈ s then ⟨f y, hle y (hf y hy)⟩ else 0
  have hfW_mem : ∀ y ∈ s, fW y ∈ (fam y).comap W.subtype := fun y hy ↦ by
    simpa [fW, hy] using hf y hy
  have hfW_sum : ∑ y ∈ s, fW y = 0 := by
    apply Subtype.ext; simp only [Submodule.coe_sum, ZeroMemClass.coe_zero]
    exact (Finset.sum_congr rfl fun y hy ↦ by simp [fW, hy]).trans hsum
  have h0 := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp hind s fW hfW_mem hfW_sum z hz
  simpa [fW, hz] using congrArg Subtype.val h0

private lemma le_iSup_of_comap_subtype_eq_top {K N κ : Type*} [Field K] [AddCommGroup N]
    [Module K N] (S : Submodule K N) {W : Submodule K S} {fam : κ → Submodule K S}
    (htop : ⨆ z : κ, (fam z).comap W.subtype = ⊤) : W ≤ ⨆ z : κ, fam z := fun f hf ↦ by
  have hw : (⟨f, hf⟩ : W) ∈ ⨆ z : κ, (fam z).comap W.subtype := htop.symm ▸ Submodule.mem_top
  have hrec : ∀ w : W, w ∈ ⨆ z : κ, (fam z).comap W.subtype → (w : S) ∈ ⨆ z : κ, fam z :=
    fun w hw' ↦ by
      induction hw' using Submodule.iSup_induction' with
      | mem z _ hy => exact Submodule.mem_iSup_of_mem z hy
      | zero => exact Submodule.zero_mem _
      | add _ _ _ _ ih1 ih2 => exact Submodule.add_mem _ ih1 ih2
  exact hrec ⟨f, hf⟩ hw

private lemma two_le_factorization_two_of_four_dvd {m : ℕ} (hm_pos : 0 < m) (h4 : 4 ∣ m) :
    2 ≤ m.factorization 2 := by
  let β := m.factorization 2
  have hord : m = 2 ^ β * (m / 2 ^ β) := (Nat.ordProj_mul_ordCompl_eq_self m 2).symm
  have hndvd : ¬ 2 ∣ (m / 2 ^ β) := Nat.not_dvd_ordCompl Nat.prime_two hm_pos.ne'
  by_contra hlt
  have h4dvd : 4 ∣ 2 ^ β * (m / 2 ^ β) := hord ▸ h4
  rcases Nat.eq_zero_or_pos β with h0 | h1
  · exact hndvd (dvd_trans ⟨2, rfl⟩ (by simpa [h0] using h4dvd))
  · have hb1 : β = 1 := by omega
    obtain ⟨d, hd⟩ := (by simpa [hb1] using h4dvd : 4 ∣ 2 * (m / 2 ^ β))
    exact hndvd ⟨d, by omega⟩

private lemma odd_ordCompl_two {m : ℕ} (hm_pos : 0 < m) : Odd (m / 2 ^ (m.factorization 2)) :=
  Nat.odd_iff.mpr ((Nat.mod_two_eq_zero_or_one _).resolve_left fun h0 ↦
    Nat.not_dvd_ordCompl Nat.prime_two hm_pos.ne' (Nat.dvd_of_mod_eq_zero h0))

private lemma two_ne_zero_fixedSubfield {K L : Type*} [Field K] [Field L] [Algebra K L]
    (h2 : (2 : K) ≠ 0) (σ : L ≃ₐ[K] L) (i : ℕ) : (2 : fixedSubfield K L σ i) ≠ 0 := fun h0 ↦
  h2 ((algebraMap K (fixedSubfield K L σ i)).injective
    (by simpa only [map_ofNat, map_zero] using h0))

private lemma zpowers_toFixedField_mem {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] (σ : L ≃ₐ[K] L) (i : ℕ) (ρ : L ≃ₐ[fixedSubfield K L σ i] L) :
    ρ ∈ Subgroup.zpowers (σ ^ i).toFixedFieldAlgEquiv := by
  have hmem : (ρ : L ≃ₐ[IntermediateField.fixedField (Subgroup.zpowers (σ ^ i))] L) ∈
      Subgroup.zpowers (σ ^ i).toFixedFieldAlgEquiv := by
    rw [AlgEquiv.zpowers_toFixedFieldAlgEquiv_eq_top]; exact Subgroup.mem_top _
  obtain ⟨z, hz⟩ := hmem
  exact ⟨z, AlgEquiv.ext fun x ↦ AlgEquiv.congr_fun hz x⟩

end Helpers

/-! ### 1. Remark 4.3: `n/2`-Dimensional `n`-Subspace in `A^i` -/

section Remark43

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

/-- **Remark 4.3**: in a cyclic Galois extension $L / K$ of even degree $n = [L : K]$
($\mathrm{char}(K) \neq 2$) with $\mathrm{Gal}(L / K) = \langle \sigma \rangle$, whenever
$\mathrm{ord}(\sigma^i)$ is even there exists an $n$-subspace of dimension $n / 2$ inside $A^i$. -/
theorem exists_constRank_half_subspace_of_even_orderOf (h2 : (2 : K) ≠ 0)
    (heven_n : Even (Module.finrank K L)) {σ : L ≃ₐ[K] L}
    (hσ : ∀ τ : L ≃ₐ[K] L, τ ∈ Subgroup.zpowers σ) {i : ℕ} (heven : Even (orderOf (σ ^ i))) :
    ∃ W : Submodule K (LinearMap.BilinMap.altSubmodule K L K), W ≤ skewSubspace K L (σ ^ i) ∧
      Module.finrank K W = Module.finrank K L / 2 ∧ IsConstRankSubspace (Module.finrank K L) W := by
  by_cases hord2 : orderOf (σ ^ i) = 2
  · exact ⟨skewSubspace K L (σ ^ i), le_rfl, finrank_skewSubspace_of_orderOf_eq_two (σ ^ i) hord2,
      isConstRankSubspace_skewSubspace_of_orderOf_eq_two (σ ^ i) hord2⟩
  · have hsq : (σ ^ i) ^ 2 ≠ 1 := fun h1 ↦ by
      have hle := Nat.le_of_dvd two_pos (orderOf_dvd_of_pow_eq_one h1)
      have hne1 : orderOf (σ ^ i) ≠ 1 := fun h ↦ Nat.not_even_one (h ▸ heven)
      have := orderOf_pos (σ ^ i); omega
    by_cases hmod4 : 4 ∣ orderOf (σ ^ i)
    · have : FiniteDimensional (fixedSubfield K L σ i) L :=
        IntermediateField.finiteDimensional_right _
      have : IsGalois (fixedSubfield K L σ i) L :=
        IntermediateField.isGalois_fixedField (Subgroup.zpowers (σ ^ i))
      set m := orderOf (σ ^ i)
      have hm_pos : 0 < m := orderOf_pos _
      have hfinF : Module.finrank (fixedSubfield K L σ i) L =
          2 ^ (m.factorization 2) * (m / 2 ^ (m.factorization 2)) := by
        rw [finrank_fixedSubfield_top]; exact (Nat.ordProj_mul_ordCompl_eq_self m 2).symm
      let W₀ := (eigenspaceNeg (fixedSubfield K L σ i) L (σ ^ i).toFixedFieldAlgEquiv
        (Module.finrank (fixedSubfield K L σ i) L / 2)).map
          (skewFormMap (fixedSubfield K L σ i) L (σ ^ i).toFixedFieldAlgEquiv)
      have hW₀_le : W₀ ≤ skewSubspace (fixedSubfield K L σ i) L (σ ^ i).toFixedFieldAlgEquiv := by
        rintro _ ⟨b, _, rfl⟩; exact ⟨b, rfl⟩
      have hW₀_rk : IsConstRankSubspace m W₀ := by
        have h := isConstRankSubspace_map_skewFormMap_eigenspaceNeg_half
          (two_ne_zero_fixedSubfield h2 σ i) (two_le_factorization_two_of_four_dvd hm_pos hmod4)
          (odd_ordCompl_two hm_pos) hfinF (zpowers_toFixedField_mem σ i)
        change IsConstRankSubspace (Module.finrank (fixedSubfield K L σ i) L) W₀ at h
        rwa [finrank_fixedSubfield_top] at h
      have hW₀_dim : Module.finrank (fixedSubfield K L σ i) W₀ = m / 2 := by
        have h := finrank_map_skewFormMap_eigenspaceNeg_half
          (two_ne_zero_fixedSubfield h2 σ i) (two_le_factorization_two_of_four_dvd hm_pos hmod4)
          (odd_ordCompl_two hm_pos) hfinF (zpowers_toFixedField_mem σ i)
        change Module.finrank (fixedSubfield K L σ i) W₀ =
          Module.finrank (fixedSubfield K L σ i) L / 2 at h
        rwa [finrank_fixedSubfield_top] at h
      refine ⟨transferSkewSubspace K L σ i W₀, transferSkewSubspace_le σ i W₀, ?_,
        isConstRankSubspace_finrank_transferSkewSubspace σ i hsq hW₀_rk⟩
      rw [finrank_transferSkewSubspace σ i hsq hW₀_le, hW₀_dim]
      have hdvd_ord : m ∣ Module.finrank K L := by
        have hord_σ : orderOf σ = Module.finrank K L := by
          rw [orderOf_eq_card_of_forall_mem_zpowers hσ, IsGalois.card_aut_eq_finrank]
        exact hord_σ ▸ orderOf_pow_dvd i
      apply Nat.mul_right_cancel two_pos
      calc (Module.finrank K L / m * (m / 2)) * 2
          = (Module.finrank K L / m) * (m / 2 * 2) := by ring
        _ = Module.finrank K L := by
            rw [Nat.div_mul_cancel heven.two_dvd, Nat.div_mul_cancel hdvd_ord]
        _ = Module.finrank K L / 2 * 2 := (Nat.div_mul_cancel heven_n.two_dvd).symm
    · have hmod2 : orderOf (σ ^ i) % 4 = 2 := by obtain ⟨r, hr⟩ := heven; omega
      obtain ⟨U, _, hsup, _, hU_dim, hU_rk, _, _⟩ :=
        exists_constRank_decomp_of_orderOf_mod_four_eq_two heven_n hσ hmod2 hord2
      exact ⟨U, le_sup_left.trans hsup.le, hU_dim, hU_rk⟩

end Remark43

/-! ### 2. Remark 4.6 Part 1 and Corollaries 4.4–4.5 (`¬ IsSquare (-1 : L)`) -/

section NotIsSquareNegOne

private lemma sq_eq_one_of_pow_two_eq_one_of_not_isSquare_neg_one {F : Type*} [Field F]
    (hnsq : ¬ IsSquare (-1 : F)) : ∀ {r : ℕ} {η : F}, η ^ (2 ^ r) = 1 → η ^ 2 = 1
  | 0, _, h => by rw [pow_zero, pow_one] at h; rw [h, one_pow]
  | r + 1, η, h => by
      have ih := sq_eq_one_of_pow_two_eq_one_of_not_isSquare_neg_one hnsq
        (r := r) (η := η ^ 2) (by rwa [pow_succ', pow_mul] at h)
      exact (sq_eq_one_iff.mp ih).elim id fun hm1 ↦ False.elim (hnsq ⟨η, by rw [← sq, hm1]⟩)

private lemma eq_one_or_neg_one_contra {K L : Type*} [Field K] [Field L] [Algebra K L]
    (h2 : (2 : K) ≠ 0) {σ : L ≃ₐ[K] L} {η : L} (hsq1 : η ^ 2 = 1) (hση : σ η = -η⁻¹) :
    False := by
  have h2L : (2 : L) ≠ 0 := fun h0 ↦
    h2 ((algebraMap K L).injective (by simpa only [map_ofNat, map_zero] using h0))
  rcases sq_eq_one_iff.mp hsq1 with rfl | rfl
  · exact h2L (by linear_combination (by simpa using hση : (1 : L) = -1))
  · exact h2L (by linear_combination -(by simpa using hση : (-1 : L) = 1))

private lemma isInternal_restrictScalars {K F L ι : Type*} [Field K] [Field F] [AddCommGroup L]
    [Module K L] [Module F L] [Algebra K F] [IsScalarTower K F L] [DecidableEq ι]
    {A : ι → Submodule F L} (hA : DirectSum.IsInternal A) :
    DirectSum.IsInternal (fun j ↦ (A j).restrictScalars K) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
    intro s f hf hsum j hj
    exact (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero A).mp hA.submodule_iSupIndep
      s f hf hsum j hj
  · rw [eq_top_iff]
    intro x _
    have hx : x ∈ ⨆ j, A j := hA.submodule_iSup_eq_top.symm ▸ Submodule.mem_top
    have hrec : ∀ y : L, y ∈ ⨆ j, A j → y ∈ ⨆ j, (A j).restrictScalars K := fun y hy ↦ by
      induction hy using Submodule.iSup_induction' with
      | mem j z hz => exact Submodule.mem_iSup_of_mem j hz
      | zero => exact Submodule.zero_mem _
      | add _ _ _ _ ih1 ih2 => exact Submodule.add_mem _ ih1 ih2
    exact hrec x hx

section CoreDecomp

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

private lemma skewSubspace_decomp_of_no_twisted_root (h2 : (2 : K) ≠ 0) {α k : ℕ}
    (hα : 2 ≤ α) (hk : Odd k) (hn : Module.finrank K L = 2 ^ α * k) {σ : L ≃ₐ[K] L}
    (hσ : ∀ τ : L ≃ₐ[K] L, τ ∈ Subgroup.zpowers σ)
    (hno : ∀ ⦃r : ℕ⦄, 1 ≤ r → r ≤ α - 1 → ∀ {η : L}, η ^ (2 ^ r) = 1 → σ η ≠ -η⁻¹) :
    HasSkewSubspaceConstRankDecomp K L σ α k := by
  let V₁ := (eigenspacePos K L σ k).map (skewFormMap K L σ)
  let V₂ := (eigenspaceNeg K L σ k).map (skewFormMap K L σ)
  let E : Finset.Icc 1 (α - 1) → Submodule K (LinearMap.BilinMap.altSubmodule K L K) :=
    fun r ↦ (eigenspaceNeg K L σ (Module.finrank K L / 2 ^ (r : ℕ))).map (skewFormMap K L σ)
  have hdec := isInternal_skewSubspace_eigenspace_decomp h2 hα hk hn hσ
  have hsq : σ ^ 2 ≠ 1 := sq_ne_one_of_finrank_eq_pow_mul hα hk hn hσ
  refine ⟨V₁, V₂, E,
    by rintro _ ⟨b, _, rfl⟩; exact ⟨b, rfl⟩,
    by rintro _ ⟨b, _, rfl⟩; exact ⟨b, rfl⟩,
    fun _ ↦ by rintro _ ⟨b, _, rfl⟩; exact ⟨b, rfl⟩,
    by convert hdec using 1; funext x; rcases x with (_ | _) | r <;> rfl,
    finrank_map_skewFormMap_eigenspacePos hα hk hn hσ,
    isConstRankSubspace_map_skewFormMap_eigenspacePos hα hk hn hσ,
    finrank_map_skewFormMap_eigenspaceNeg h2 hα hk hn hσ,
    isConstRankSubspace_map_skewFormMap_eigenspaceNeg hα hk hn hσ, fun r ↦ ?_⟩
  have hr := Finset.mem_Icc.mp r.2
  refine ⟨by rw [finrank_map_skewFormMap hsq]; exact
      finrank_eigenspaceNeg_div_pow_two h2 hα hk hn hσ hr.1 hr.2, ?_⟩
  rw [isConstRankSubspace_finrank_iff_nondegenerate]
  rintro f ⟨b, hb_mem, rfl⟩ hne
  have hb0 : b ≠ 0 := by rintro rfl; exact hne (map_zero (skewFormMap K L σ))
  by_contra hdeg
  obtain ⟨hpow, hση⟩ :=
    (not_nondegenerate_skewForm_iff_of_mem_eigenspaceNeg hα hk hn hσ hr.1 hr.2 hb_mem hb0).mp hdeg
  exact hno hr.1 hr.2 hpow hση

/-- **Decomposition of $A^1$ when $-1 \notin L^2$ (Remark 4.6 Part 1)**. -/
theorem skewSubspace_decomp_of_not_isSquare_neg_one (h2 : (2 : K) ≠ 0) {α k : ℕ}
    (hα : 2 ≤ α) (hk : Odd k) (hn : Module.finrank K L = 2 ^ α * k) {σ : L ≃ₐ[K] L}
    (hσ : ∀ τ : L ≃ₐ[K] L, τ ∈ Subgroup.zpowers σ) (hnsq : ¬ IsSquare (-1 : L)) :
    HasSkewSubspaceConstRankDecomp K L σ α k :=
  skewSubspace_decomp_of_no_twisted_root h2 hα hk hn hσ fun _ _ _ _ hpow hση ↦
    eq_one_or_neg_one_contra h2
      (sq_eq_one_of_pow_two_eq_one_of_not_isSquare_neg_one hnsq hpow) hση

private lemma finrank_map_restrictScalars_skewFormMap {σ : L ≃ₐ[K] L} (i : ℕ)
    (hsq : (σ ^ i) ^ 2 ≠ 1) (S : Submodule (fixedSubfield K L σ i) L) :
    Module.finrank K ((S.restrictScalars K).map (skewFormMap K L (σ ^ i))) =
      (Module.finrank K L / orderOf (σ ^ i)) * Module.finrank (fixedSubfield K L σ i) S := by
  let _ : IsScalarTower K (fixedSubfield K L σ i) L :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hmap : Module.finrank K ((S.restrictScalars K).map (skewFormMap K L (σ ^ i))) =
      Module.finrank K (S.restrictScalars K) := finrank_map_skewFormMap hsq _
  have hmul : Module.finrank K (S.restrictScalars K) =
      Module.finrank K (fixedSubfield K L σ i) *
        Module.finrank (fixedSubfield K L σ i) (S.restrictScalars K) :=
    (Module.finrank_mul_finrank K (fixedSubfield K L σ i) (S.restrictScalars K)).symm
  have hres : Module.finrank (fixedSubfield K L σ i) (S.restrictScalars K) =
      Module.finrank (fixedSubfield K L σ i) S :=
    (Submodule.restrictScalarsEquiv K (fixedSubfield K L σ i) L S).finrank_eq
  rw [hmap, hmul, hres, finrank_fixedSubfield]

private lemma skewSubspace_pow_decomp_of_no_twisted_root (h2 : (2 : K) ≠ 0) {σ : L ≃ₐ[K] L}
    (hσ : ∀ τ : L ≃ₐ[K] L, τ ∈ Subgroup.zpowers σ) {i β k' : ℕ} (hβ : 2 ≤ β) (hk' : Odd k')
    (hord : orderOf (σ ^ i) = 2 ^ β * k')
    (hno : ∀ ⦃r : ℕ⦄, 1 ≤ r → r ≤ β - 1 → ∀ {η : L}, η ^ (2 ^ r) = 1 → (σ ^ i) η ≠ -η⁻¹) :
    HasSkewSubspacePowConstRankDecomp K L σ i β k' := by
  let F := fixedSubfield K L σ i
  let τ : L ≃ₐ[F] L := (σ ^ i).toFixedFieldAlgEquiv
  let _ : IsScalarTower K F L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hsq : (σ ^ i) ^ 2 ≠ 1 := fun h1 ↦ by
    have hle := Nat.le_of_dvd two_pos (orderOf_dvd_of_pow_eq_one h1)
    have h4le : 4 ≤ orderOf (σ ^ i) := hord ▸
      Nat.mul_le_mul (Nat.pow_le_pow_right two_pos hβ) hk'.pos
    omega
  have heven_ord : Even (orderOf (σ ^ i)) := by
    have hpow : 2 ^ β = 2 * 2 ^ (β - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [hord, hpow, mul_assoc]; exact even_two_mul _
  have hdvd_ord : orderOf (σ ^ i) ∣ Module.finrank K L := by
    have hord_σ : orderOf σ = Module.finrank K L := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hσ, IsGalois.card_aut_eq_finrank]
    exact hord_σ ▸ orderOf_pow_dvd i
  let S₁ : Submodule F L := eigenspacePos F L τ k'
  let S₂ : Submodule F L := eigenspaceNeg F L τ k'
  let SE : Finset.Icc 1 (β - 1) → Submodule F L :=
    fun r ↦ eigenspaceNeg F L τ (orderOf (σ ^ i) / 2 ^ (r : ℕ))
  have hF_props : DirectSum.IsInternal (Sum.elim (fun b : Bool ↦ cond b S₁ S₂) SE) ∧
      Module.finrank F S₁ = k' ∧ Module.finrank F S₂ = k' ∧
      (∀ b ∈ S₁, ¬ (skewForm F L τ b : LinearMap.BilinForm F L).Nondegenerate) ∧
      (∀ b ∈ S₂, ¬ (skewForm F L τ b : LinearMap.BilinForm F L).Nondegenerate) ∧
      (∀ r : Finset.Icc 1 (β - 1), Module.finrank F (SE r) = orderOf (σ ^ i) / 2 ^ (r : ℕ) ∧
        ∀ b ∈ SE r, b ≠ 0 → (skewForm F L τ b : LinearMap.BilinForm F L).Nondegenerate) := by
    have : FiniteDimensional F L := IntermediateField.finiteDimensional_right _
    have : IsGalois F L := IntermediateField.isGalois_fixedField (Subgroup.zpowers (σ ^ i))
    have h2F : (2 : F) ≠ 0 := two_ne_zero_fixedSubfield h2 σ i
    have hτ : ∀ ρ : L ≃ₐ[F] L, ρ ∈ Subgroup.zpowers τ := zpowers_toFixedField_mem σ i
    have hfin_top : Module.finrank F L = orderOf (σ ^ i) := finrank_fixedSubfield_top σ i
    have hfinF : Module.finrank F L = 2 ^ β * k' := hfin_top.trans hord
    have hdec_raw := isInternal_eigenspace_decomp h2F hβ hk' hfinF hτ
    have hdecL : DirectSum.IsInternal (Sum.elim (fun b : Bool ↦ cond b S₁ S₂) SE) := by
      convert hdec_raw using 1
      funext x; rcases x with (_ | _) | r
      · rfl
      · rfl
      · simp only [Sum.elim_inr, SE, hfin_top]
    refine ⟨hdecL, finrank_eigenspacePos_odd_part hk' hfinF hτ,
      finrank_eigenspaceNeg_odd_part h2F hβ hk' hfinF hτ,
      fun b hb ↦ not_nondegenerate_skewForm_of_mem_eigenspacePos hβ hk' hfinF hτ hb,
      fun b hb ↦ not_nondegenerate_skewForm_of_mem_eigenspaceNeg hβ hk' hfinF hτ hb,
      fun r ↦ ?_⟩
    have hr := Finset.mem_Icc.mp r.2
    have hSE_eq : SE r = eigenspaceNeg F L τ (Module.finrank F L / 2 ^ (r : ℕ)) := by
      simp only [SE, hfin_top]
    refine ⟨by rw [hSE_eq, finrank_eigenspaceNeg_div_pow_two h2F hβ hk' hfinF hτ hr.1 hr.2,
        hfin_top],
      fun b hb hb0 ↦ ?_⟩
    by_contra hdeg
    rw [hSE_eq] at hb
    obtain ⟨hpow, hτ_eq⟩ :=
      (not_nondegenerate_skewForm_iff_of_mem_eigenspaceNeg hβ hk' hfinF hτ hr.1 hr.2 hb hb0).mp
        hdeg
    exact hno hr.1 hr.2 hpow ((AlgEquiv.toFixedFieldAlgEquiv_apply (σ ^ i) _).symm.trans hτ_eq)
  rcases hF_props with ⟨hdecL, hS₁_dim, hS₂_dim, hS₁_deg, hS₂_deg, hSE⟩
  let V₁ := (S₁.restrictScalars K).map (skewFormMap K L (σ ^ i))
  let V₂ := (S₂.restrictScalars K).map (skewFormMap K L (σ ^ i))
  let E : Finset.Icc 1 (β - 1) → Submodule K (LinearMap.BilinMap.altSubmodule K L K) :=
    fun r ↦ ((SE r).restrictScalars K).map (skewFormMap K L (σ ^ i))
  have hdecK_raw := isInternal_comap_map_skewFormMap (σ := σ ^ i) hsq
    (isInternal_restrictScalars (K := K) hdecL)
  have hdecK : DirectSum.IsInternal (Sum.elim
      (fun b : Bool ↦ (cond b V₁ V₂).comap (skewSubspace K L (σ ^ i)).subtype)
      (fun r : Finset.Icc 1 (β - 1) ↦ (E r).comap (skewSubspace K L (σ ^ i)).subtype)) := by
    convert hdecK_raw using 1
    funext x; rcases x with (_ | _) | r <;> rfl
  have hdim_eq : k' * (Module.finrank K L / orderOf (σ ^ i)) = Module.finrank K L / 2 ^ β := by
    apply Nat.mul_right_cancel (pow_pos two_pos β)
    rw [Nat.div_mul_cancel (dvd_trans ⟨k', hord⟩ hdvd_ord)]
    calc (k' * (Module.finrank K L / orderOf (σ ^ i))) * 2 ^ β
        = (Module.finrank K L / orderOf (σ ^ i)) * (2 ^ β * k') := by ring
      _ = Module.finrank K L := by rw [← hord, Nat.div_mul_cancel hdvd_ord]
  have hV₁_d : Module.finrank K V₁ = k' * (Module.finrank K L / orderOf (σ ^ i)) := by
    rw [finrank_map_restrictScalars_skewFormMap i hsq S₁, hS₁_dim, mul_comm]
  have hV₂_d : Module.finrank K V₂ = k' * (Module.finrank K L / orderOf (σ ^ i)) := by
    rw [finrank_map_restrictScalars_skewFormMap i hsq S₂, hS₂_dim, mul_comm]
  have hord2 : orderOf (σ ^ i) = 2 * (orderOf (σ ^ i) / 2) :=
    (Nat.mul_div_cancel' heven_ord.two_dvd).symm
  have hdiv_r : Module.finrank K L / (orderOf (σ ^ i) / 2) =
      2 * (Module.finrank K L / orderOf (σ ^ i)) := by
    obtain ⟨q, hq⟩ := hdvd_ord
    set d := orderOf (σ ^ i) / 2
    have hd_pos : 0 < d := by have := orderOf_pos (σ ^ i); omega
    have h1 : (2 * d * q) / d = 2 * q := by
      rw [mul_assoc, mul_comm d q, ← mul_assoc, Nat.mul_div_cancel _ hd_pos]
    have h2 : (orderOf (σ ^ i) * q) / orderOf (σ ^ i) = q :=
      Nat.mul_div_cancel_left q (orderOf_pos (σ ^ i))
    rw [hq, h2, hord2]; exact h1
  have hdeg_rk : ∀ {S : Submodule F L},
      (∀ b ∈ S, ¬ (skewForm F L τ b : LinearMap.BilinForm F L).Nondegenerate) →
      IsConstRankSubspace (Module.finrank K L - 2 * (Module.finrank K L / orderOf (σ ^ i)))
        ((S.restrictScalars K).map (skewFormMap K L (σ ^ i))) := by
    rintro S hdeg f ⟨b, hbS, rfl⟩ hf0
    have hb0 : b ≠ 0 := by rintro rfl; exact hf0 (map_zero (skewFormMap K L (σ ^ i)))
    have hdegK : ¬ (skewForm K L (σ ^ i) b : LinearMap.BilinForm K L).Nondegenerate :=
      fun h ↦ hdeg b hbS ((nondegenerate_skewForm_iff_fixedSubfield σ i b).mp h)
    have hrk := (bilinRank_skewForm_eq_sub_iff_not_nondegenerate (σ ^ i) hord2 hb0).mpr hdegK
    rwa [hdiv_r] at hrk
  refine ⟨V₁, V₂, E,
    by rintro _ ⟨b, _, rfl⟩; exact ⟨b, rfl⟩,
    by rintro _ ⟨b, _, rfl⟩; exact ⟨b, rfl⟩,
    fun _ ↦ by rintro _ ⟨b, _, rfl⟩; exact ⟨b, rfl⟩,
    hdecK, hV₁_d, hV₁_d.trans hdim_eq, hdeg_rk hS₁_deg,
    hV₂_d, hV₂_d.trans hdim_eq, hdeg_rk hS₂_deg, fun r ↦ ?_⟩
  refine ⟨?_, ?_⟩
  · rw [finrank_map_restrictScalars_skewFormMap i hsq (SE r), (hSE r).1]
    have hr := Finset.mem_Icc.mp r.2
    have hpow_dvd : 2 ^ (r : ℕ) ∣ orderOf (σ ^ i) := by
      have hpow : 2 ^ β = 2 ^ (r : ℕ) * 2 ^ (β - (r : ℕ)) := by
        rw [← pow_add, Nat.add_sub_of_le (by omega)]
      rw [hord, hpow, mul_assoc]; exact dvd_mul_right _ _
    apply Nat.mul_right_cancel (pow_pos two_pos (r : ℕ))
    rw [Nat.div_mul_cancel (dvd_trans hpow_dvd hdvd_ord)]
    calc (Module.finrank K L / orderOf (σ ^ i) * (orderOf (σ ^ i) / 2 ^ (r : ℕ))) * 2 ^ (r : ℕ)
        = (Module.finrank K L / orderOf (σ ^ i)) *
            (orderOf (σ ^ i) / 2 ^ (r : ℕ) * 2 ^ (r : ℕ)) := by ring
      _ = Module.finrank K L := by rw [Nat.div_mul_cancel hpow_dvd, Nat.div_mul_cancel hdvd_ord]
  · rw [isConstRankSubspace_finrank_iff_nondegenerate]
    rintro f ⟨b, hb_mem, rfl⟩ hf0
    have hb0 : b ≠ 0 := by rintro rfl; exact hf0 (map_zero (skewFormMap K L (σ ^ i)))
    exact (nondegenerate_skewForm_iff_fixedSubfield σ i b).mpr ((hSE r).2 b hb_mem hb0)

/-- **Corollary 4.4 (repaired) when $-1 \notin L^2$**. -/
theorem skewSubspace_pow_decomp_of_not_isSquare_neg_one (h2 : (2 : K) ≠ 0) {σ : L ≃ₐ[K] L}
    (hσ : ∀ τ : L ≃ₐ[K] L, τ ∈ Subgroup.zpowers σ) (hnsq : ¬ IsSquare (-1 : L))
    {i β k' : ℕ} (hβ : 2 ≤ β) (hk' : Odd k') (hord : orderOf (σ ^ i) = 2 ^ β * k') :
    HasSkewSubspacePowConstRankDecomp K L σ i β k' :=
  skewSubspace_pow_decomp_of_no_twisted_root h2 hσ hβ hk' hord fun _ _ _ _ hpow hση ↦
    eq_one_or_neg_one_contra h2
      (sq_eq_one_of_pow_two_eq_one_of_not_isSquare_neg_one hnsq hpow) hση

/-- **Counterexample to compiled Corollary 4.4's $n / 2^i$ and $n - 2$ formulas**: in any cyclic
Galois extension $L / K$ of degree $n = 8$ ($\mathrm{Gal}(L / K) = \langle \sigma \rangle$), at
$i = 2$ we have $\mathrm{ord}(\sigma^2) = 4$, yet every form in $A^2$ has rank $\neq 6 = 8 - 2$,
and $2 + 2 + 8 / 2^2 = 6 < 8 = \dim_K(A^2)$ precludes an internal direct-sum decomposition. -/
theorem not_exists_compiled_corollary44_decomp_of_finrank_eq_eight {σ : L ≃ₐ[K] L}
    (hσ : ∀ τ : L ≃ₐ[K] L, τ ∈ Subgroup.zpowers σ) (hn : Module.finrank K L = 8) :
    orderOf (σ ^ 2) = 2 ^ 2 * 1 ∧
      Module.finrank K (skewSubspace K L (σ ^ 2)) = 8 ∧
      (∀ f ∈ skewSubspace K L (σ ^ 2), bilinRank (f : LinearMap.BilinForm K L) ≠ 8 - 2) ∧
      ¬ ∃ V₁ V₂ E₁ : Submodule K (LinearMap.BilinMap.altSubmodule K L K),
        DirectSum.IsInternal (Sum.elim
          (fun b : Bool ↦ (cond b V₁ V₂).comap (skewSubspace K L (σ ^ 2)).subtype)
          (fun _ : Finset.Icc 1 (2 - 1) ↦ E₁.comap (skewSubspace K L (σ ^ 2)).subtype)) ∧
        Module.finrank K V₁ = 1 * (8 / orderOf (σ ^ 2)) ∧
        Module.finrank K V₂ = 1 * (8 / orderOf (σ ^ 2)) ∧
        Module.finrank K E₁ = 8 / 2 ^ 2 := by
  have hord_σ : orderOf σ = 8 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hσ, IsGalois.card_aut_eq_finrank, hn]
  have hord2 : orderOf (σ ^ 2) = 4 := by
    rw [orderOf_pow_of_dvd (by decide) (by rw [hord_σ]; decide), hord_σ]
  have hsq : (σ ^ 2) ^ 2 ≠ 1 := fun h1 ↦ by
    have hdvd := orderOf_dvd_of_pow_eq_one h1; rw [hord2] at hdvd; omega
  have hdimA2 : Module.finrank K (skewSubspace K L (σ ^ 2)) = 8 := by
    rw [finrank_skewSubspace_of_sq_ne_one (σ ^ 2) hsq, hn]
  refine ⟨by omega, hdimA2, ?_, ?_⟩
  · rintro _ ⟨b, rfl⟩ hrk
    by_cases hb : b = 0
    · subst hb
      have hz : skewForm K L (σ ^ 2) 0 = 0 := map_zero (skewFormMap K L (σ ^ 2))
      change bilinRank (skewForm K L (σ ^ 2) 0 : LinearMap.BilinForm K L) = 8 - 2 at hrk
      rw [hz, ZeroMemClass.coe_zero, (bilinRank_eq_zero_iff 0).mpr rfl] at hrk; omega
    · have hdich := bilinRank_skewForm_of_orderOf_eq_two_mul (σ ^ 2) (r := 2) (by omega) hb
      rw [hn] at hdich
      change bilinRank (skewForm K L (σ ^ 2) b : LinearMap.BilinForm K L) = 8 - 2 at hrk
      rcases hdich with h4 | h8 <;> omega
  · rintro ⟨V₁, V₂, E₁, hdec, hV₁_dim, hV₂_dim, hE₁_dim⟩
    have hle := finrank_le_of_isInternal_bool_unit (LinearMap.BilinMap.altSubmodule K L K) hdec
    rw [hord2] at hV₁_dim hV₂_dim; omega

private lemma altSubmodule_decomp_of_pow_decomp (heven : Even (Module.finrank K L))
    {σ : L ≃ₐ[K] L} (hσ : ∀ τ : L ≃ₐ[K] L, τ ∈ Subgroup.zpowers σ)
    (hpow4 : ∀ i : {i : Finset.Ico 1 (Module.finrank K L / 2) // 4 ∣ orderOf (σ ^ (i : ℕ))},
      HasSkewSubspacePowConstRankDecomp K L σ (i.1 : ℕ)
        ((orderOf (σ ^ (i.1 : ℕ))).factorization 2)
        (orderOf (σ ^ (i.1 : ℕ)) / 2 ^ ((orderOf (σ ^ (i.1 : ℕ))).factorization 2))) :
    HasAltConstRankDecomp K L σ := by
  classical
  obtain ⟨hdec_cyc, hB_props, hA_props⟩ := cyclic_even_directSum_isInternal σ hσ heven
  have hex2 : ∀ i : {i : Finset.Ico 1 (Module.finrank K L / 2) // orderOf (σ ^ (i : ℕ)) % 4 = 2},
      ∃ Uᵢ Vᵢ : Submodule K (LinearMap.BilinMap.altSubmodule K L K),
        Uᵢ ⊔ Vᵢ = skewSubspace K L (σ ^ (i.1 : ℕ)) ∧ Disjoint Uᵢ Vᵢ ∧
        Module.finrank K Uᵢ = Module.finrank K L / 2 ∧
        IsConstRankSubspace (Module.finrank K L) Uᵢ ∧
        Module.finrank K Vᵢ = Module.finrank K L / 2 ∧
        IsConstRankSubspace
          (Module.finrank K L - 2 * (Module.finrank K L / orderOf (σ ^ (i.1 : ℕ)))) Vᵢ :=
    fun i ↦ exists_constRank_decomp_of_orderOf_mod_four_eq_two heven hσ i.2 fun h2 ↦
      (hA_props i.1).1 (by have hp := pow_orderOf_eq_one (σ ^ (i.1 : ℕ)); rwa [h2] at hp)
  choose U V hUV using hex2
  choose V₁ V₂ E hV4 using hpow4
  let J := Unit ⊕
    ({i : Finset.Ico 1 (Module.finrank K L / 2) // orderOf (σ ^ (i : ℕ)) % 4 = 2} × Bool) ⊕
    {i : Finset.Ico 1 (Module.finrank K L / 2) // Odd (orderOf (σ ^ (i : ℕ)))} ⊕
    (Σ i : {i : Finset.Ico 1 (Module.finrank K L / 2) // 4 ∣ orderOf (σ ^ (i : ℕ))},
      Bool ⊕ Finset.Icc 1 ((orderOf (σ ^ (i.1 : ℕ))).factorization 2 - 1))
  let F : J → Submodule K (LinearMap.BilinMap.altSubmodule K L K) := Sum.elim
    (fun _ : Unit ↦ skewSubspace K L (σ ^ (Module.finrank K L / 2)))
    (Sum.elim (fun p ↦ cond p.2 (U p.1) (V p.1))
      (Sum.elim (fun i ↦ skewSubspace K L (σ ^ (i.1 : ℕ)))
        (fun q ↦ Sum.elim (fun b : Bool ↦ cond b (V₁ q.1) (V₂ q.1)) (E q.1) q.2)))
  let G := Sum.elim (fun _ : Unit ↦ skewSubspace K L (σ ^ (Module.finrank K L / 2)))
    (fun i : Finset.Ico 1 (Module.finrank K L / 2) ↦ skewSubspace K L (σ ^ (i : ℕ)))
  let π : J → Unit ⊕ Finset.Ico 1 (Module.finrank K L / 2) := fun
    | Sum.inl () => Sum.inl ()
    | Sum.inr (Sum.inl p) => Sum.inr p.1.1
    | Sum.inr (Sum.inr (Sum.inl i)) => Sum.inr i.1
    | Sum.inr (Sum.inr (Sum.inr q)) => Sum.inr q.1.1
  have hF_le : ∀ x : J, F x ≤ G (π x) := by
    rintro (_ | ⟨⟨i, b⟩ | ⟨i | ⟨i, s⟩⟩⟩)
    · exact le_rfl
    · cases b; exacts [le_sup_right.trans (hUV i).1.le, le_sup_left.trans (hUV i).1.le]
    · exact le_rfl
    · rcases s with (_ | _) | r; exacts [(hV4 i).2.1, (hV4 i).1, (hV4 i).2.2.1 r]
  have hfib_ind : ∀ a, iSupIndep (fun y : {x : J // π x = a} ↦ F y.1) := by
    rintro (_ | j)
    · have : Subsingleton {x : J // π x = Sum.inl ()} := ⟨by
        rintro ⟨_ | ⟨_ | ⟨_ | _⟩⟩, h1⟩ ⟨_ | ⟨_ | ⟨_ | _⟩⟩, h2⟩ <;> simp [π] at h1 h2 ⊢⟩
      exact iSupIndep_subsingleton _
    · rcases Nat.even_or_odd (orderOf (σ ^ (j : ℕ))) with hj_ev | hj_odd
      · by_cases hj4 : 4 ∣ orderOf (σ ^ (j : ℕ))
        · let i4 : {i : Finset.Ico 1 (Module.finrank K L / 2) // 4 ∣ orderOf (σ ^ (i : ℕ))} :=
            ⟨j, hj4⟩
          let κ := Bool ⊕ Finset.Icc 1 ((orderOf (σ ^ (i4.1 : ℕ))).factorization 2 - 1)
          let fam := Sum.elim (fun b : Bool ↦ cond b (V₁ i4) (V₂ i4)) (E i4)
          have hfam_le : ∀ z : κ, fam z ≤ skewSubspace K L (σ ^ (j : ℕ)) := by
            rintro ((_ | _) | r); exacts [(hV4 i4).2.1, (hV4 i4).1, (hV4 i4).2.2.1 r]
          have hind_fam : iSupIndep fam := by
            refine iSupIndep_of_comap_subtype (LinearMap.BilinMap.altSubmodule K L K) ?_ hfam_le
            convert (hV4 i4).2.2.2.1.submodule_iSupIndep using 1
            funext z; rcases z with (_ | _) | r <;> rfl
          let emb : κ → {x : J // π x = Sum.inr j} :=
            fun z ↦ ⟨Sum.inr (Sum.inr (Sum.inr ⟨i4, z⟩)), rfl⟩
          have hemb_surj : Function.Surjective emb := by
            rintro ⟨_ | ⟨⟨i', _⟩ | ⟨i' | ⟨i', z⟩⟩⟩, hx⟩
            · simp [π] at hx
            · exfalso; have := Sum.inr.inj hx ▸ i'.2; obtain ⟨c, hc⟩ := hj4; omega
            · exfalso; have := Nat.odd_iff.mp (Sum.inr.inj hx ▸ i'.2)
              obtain ⟨c, hc⟩ := hj4; omega
            · have hi : i' = i4 := Subtype.ext (Sum.inr.inj hx); subst hi; exact ⟨z, rfl⟩
          let g := Function.surjInv hemb_surj
          have heq : (fun y : {x : J // π x = Sum.inr j} ↦ F y.1) = fam ∘ g := funext fun y ↦ by
            change F y.1 = fam (g y)
            conv_lhs => rw [← Function.surjInv_eq hemb_surj y]
            rfl
          rw [heq]; exact hind_fam.comp (Function.injective_surjInv hemb_surj)
        · let i2 : {i : Finset.Ico 1 (Module.finrank K L / 2) //
              orderOf (σ ^ (i : ℕ)) % 4 = 2} := ⟨j, by obtain ⟨r, hr⟩ := hj_ev; omega⟩
          have hind_b : iSupIndep (fun b : Bool ↦ cond b (U i2) (V i2)) :=
            (iSupIndep_pair (by decide : true ≠ false) (fun b ↦ by cases b <;> simp)).mpr
              (hUV i2).2.1
          let emb : Bool → {x : J // π x = Sum.inr j} :=
            fun b ↦ ⟨Sum.inr (Sum.inl (i2, b)), rfl⟩
          have hemb_surj : Function.Surjective emb := by
            rintro ⟨_ | ⟨⟨i', b⟩ | ⟨i' | ⟨i', _⟩⟩⟩, hx⟩
            · simp [π] at hx
            · have hi : i' = i2 := Subtype.ext (Sum.inr.inj hx); subst hi; exact ⟨b, rfl⟩
            · exfalso; have := Nat.odd_iff.mp (Sum.inr.inj hx ▸ i'.2)
              obtain ⟨r, hr⟩ := hj_ev; omega
            · exfalso; exact hj4 (Sum.inr.inj hx ▸ i'.2)
          let g := Function.surjInv hemb_surj
          have heq : (fun y : {x : J // π x = Sum.inr j} ↦ F y.1) =
              (fun b : Bool ↦ cond b (U i2) (V i2)) ∘ g := funext fun y ↦ by
            change F y.1 = cond (g y) (U i2) (V i2)
            conv_lhs => rw [← Function.surjInv_eq hemb_surj y]
            rfl
          rw [heq]; exact hind_b.comp (Function.injective_surjInv hemb_surj)
      · have huniq : ∀ y : {x : J // π x = Sum.inr j},
            y = ⟨Sum.inr (Sum.inr (Sum.inl ⟨j, hj_odd⟩)), rfl⟩ := by
          rintro ⟨_ | ⟨⟨i', _⟩ | ⟨i' | ⟨i', _⟩⟩⟩, hx⟩
          · simp [π] at hx
          · exfalso; have := Sum.inr.inj hx ▸ i'.2; have := Nat.odd_iff.mp hj_odd; omega
          · exact Subtype.ext (congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inl)
              (Subtype.ext (Sum.inr.inj hx)))
          · exfalso; obtain ⟨c, hc⟩ := Sum.inr.inj hx ▸ i'.2
            have := Nat.odd_iff.mp hj_odd; omega
        have : Subsingleton {x : J // π x = Sum.inr j} :=
          ⟨fun a b ↦ (huniq a).trans (huniq b).symm⟩
        exact iSupIndep_subsingleton _
  have hfib_sup : ∀ a, G a ≤ ⨆ y : {x : J // π x = a}, F y.1 := by
    rintro (_ | j)
    · exact le_iSup (fun y : {x : J // π x = Sum.inl ()} ↦ F y.1) ⟨Sum.inl (), rfl⟩
    · rcases Nat.even_or_odd (orderOf (σ ^ (j : ℕ))) with hj_ev | hj_odd
      · by_cases hj4 : 4 ∣ orderOf (σ ^ (j : ℕ))
        · let i4 : {i : Finset.Ico 1 (Module.finrank K L / 2) // 4 ∣ orderOf (σ ^ (i : ℕ))} :=
            ⟨j, hj4⟩
          let κ := Bool ⊕ Finset.Icc 1 ((orderOf (σ ^ (i4.1 : ℕ))).factorization 2 - 1)
          let fam := Sum.elim (fun b : Bool ↦ cond b (V₁ i4) (V₂ i4)) (E i4)
          have htop_i : ⨆ z : κ, (fam z).comap (skewSubspace K L (σ ^ (j : ℕ))).subtype = ⊤ := by
            convert (hV4 i4).2.2.2.1.submodule_iSup_eq_top using 2
            funext z; rcases z with (_ | _) | r <;> rfl
          exact (le_iSup_of_comap_subtype_eq_top (LinearMap.BilinMap.altSubmodule K L K)
            htop_i).trans (iSup_le fun z ↦
              le_iSup (fun y : {x : J // π x = Sum.inr j} ↦ F y.1)
                ⟨Sum.inr (Sum.inr (Sum.inr ⟨i4, z⟩)), rfl⟩)
        · let i2 : {i : Finset.Ico 1 (Module.finrank K L / 2) //
              orderOf (σ ^ (i : ℕ)) % 4 = 2} := ⟨j, by obtain ⟨r, hr⟩ := hj_ev; omega⟩
          let f_j : {x : J // π x = Sum.inr j} → _ := fun y ↦ F y.1
          change skewSubspace K L (σ ^ (j : ℕ)) ≤ ⨆ y, f_j y
          rw [(hUV i2).1.symm]
          exact sup_le (le_iSup f_j ⟨Sum.inr (Sum.inl (i2, true)), rfl⟩)
            (le_iSup f_j ⟨Sum.inr (Sum.inl (i2, false)), rfl⟩)
      · exact le_iSup (fun y : {x : J // π x = Sum.inr j} ↦ F y.1)
          ⟨Sum.inr (Sum.inr (Sum.inl ⟨j, hj_odd⟩)), rfl⟩
  refine ⟨U, V, V₁, V₂, E,
    isInternal_refine_of_fiberwise (LinearMap.BilinMap.altSubmodule K L K) π
      hdec_cyc.submodule_iSupIndep hdec_cyc.submodule_iSup_eq_top hF_le hfib_ind hfib_sup,
    hB_props, fun i ↦ hUV i, fun i ↦ ⟨(hA_props i.1).2.1, (hA_props i.1).2.2 i.2⟩, fun i ↦ ?_⟩
  rcases hV4 i with ⟨hV₁_le, hV₂_le, hE_le, hdec_i, _, hV₁_d, hV₁_rk, _, hV₂_d, hV₂_rk, hE⟩
  exact ⟨hV₁_le, hV₂_le, hE_le, hdec_i, hV₁_d, hV₁_rk, hV₂_d, hV₂_rk, hE⟩

/-- **Corollary 4.5 when $-1 \notin L^2$**. -/
theorem altSubmodule_decomp_of_not_isSquare_neg_one (h2 : (2 : K) ≠ 0)
    (heven : Even (Module.finrank K L)) {σ : L ≃ₐ[K] L}
    (hσ : ∀ τ : L ≃ₐ[K] L, τ ∈ Subgroup.zpowers σ) (hnsq : ¬ IsSquare (-1 : L)) :
    HasAltConstRankDecomp K L σ :=
  altSubmodule_decomp_of_pow_decomp heven hσ fun i ↦
    skewSubspace_pow_decomp_of_not_isSquare_neg_one h2 hσ hnsq
      (two_le_factorization_two_of_four_dvd (orderOf_pos _) i.2)
      (odd_ordCompl_two (orderOf_pos _)) (Nat.ordProj_mul_ordCompl_eq_self _ 2).symm

end CoreDecomp

end NotIsSquareNegOne

/-! ### 3. Remark 4.6 Part 2 (`Irreducible (X ^ 4 + 1 : K[X])`) -/

section IrreducibleXPowFourAddOne

/-- **Irreducibility criterion for $X^4 + 1$ (Remark 4.6)**: over any field $K$, $X^4 + 1 \in K[X]$
is irreducible if and only if none of $-1$, $2$, and $-2$ is a square in $K$. -/
theorem irreducible_X_pow_four_add_one_iff {K : Type*} [Field K] :
    Irreducible (Polynomial.X ^ 4 + 1 : K[X]) ↔
      ¬ IsSquare (-1 : K) ∧ ¬ IsSquare (2 : K) ∧ ¬ IsSquare (-2 : K) := by
  have hp_eq : (Polynomial.X ^ 4 + 1 : K[X]) =
      Polynomial.X ^ 4 + Polynomial.C 0 * Polynomial.X ^ 2 +
        Polynomial.C 0 * Polynomial.X + Polynomial.C 1 := by simp
  have hdeg4 : (Polynomial.X ^ 4 + 1 : K[X]).natDegree = 4 := by simp
  have hmonic : (Polynomial.X ^ 4 + 1 : K[X]).Monic := Polynomial.monic_X_pow_add_C 1 (by decide)
  constructor
  · intro hirr
    have ndvd : ∀ a b : K, ¬ (Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X + Polynomial.C b ∣
        (Polynomial.X ^ 4 + 1 : K[X])) := fun a b ⟨q, hq⟩ ↦ by
      have hdeg_f : (Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X +
          Polynomial.C b).natDegree = 2 := by compute_degree!
      rcases hirr.isUnit_or_isUnit hq with hu | hu
      · have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
      · have hq0 := Polynomial.natDegree_eq_zero_of_isUnit hu
        have hf0 : Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X + Polynomial.C b ≠ 0 :=
          fun h ↦ by simp [h] at hdeg_f
        have hq_ne : q ≠ 0 := fun h ↦ by rw [h, mul_zero] at hq; exact hirr.ne_zero hq
        have := hq ▸ Polynomial.natDegree_mul hf0 hq_ne; omega
    refine ⟨fun ⟨c, hc⟩ ↦ ndvd 0 (-c) ?_, fun ⟨c, hc⟩ ↦ ndvd c 1 ?_, fun ⟨c, hc⟩ ↦ ndvd c (-1) ?_⟩
    · rw [hp_eq, Polynomial.X_sq_add_C_mul_X_add_C_dvd_X_pow_four_add_iff]
      have hc2 : c ^ 2 = -1 := by rw [sq, ← hc]
      exact ⟨by ring, by linear_combination hc2⟩
    · rw [hp_eq, Polynomial.X_sq_add_C_mul_X_add_C_dvd_X_pow_four_add_iff]
      have hc2 : c ^ 2 = 2 := by rw [sq, ← hc]
      exact ⟨by linear_combination -c * hc2, by linear_combination -hc2⟩
    · rw [hp_eq, Polynomial.X_sq_add_C_mul_X_add_C_dvd_X_pow_four_add_iff]
      have hc2 : c ^ 2 = -2 := by rw [sq, ← hc]
      exact ⟨by linear_combination -c * hc2, by linear_combination hc2⟩
  · rintro ⟨hnsq1, hnsq2, hnsqm2⟩
    refine hmonic.irreducible_of_degree_le_five_of_not_isRoot_of_not_quadratic_dvd
      (by rw [hdeg4]; decide) (fun x hx ↦ ?_) (fun a b hdvd ↦ ?_)
    · rw [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one] at hx
      exact hnsq1 ⟨x ^ 2, by linear_combination -hx⟩
    · rw [hp_eq, Polynomial.X_sq_add_C_mul_X_add_C_dvd_X_pow_four_add_iff] at hdvd
      rcases mul_eq_zero.mp (by linear_combination -hdvd.1 : a * (a ^ 2 - 2 * b) = 0) with rfl | hab
      · exact hnsq1 ⟨b, by linear_combination -hdvd.2⟩
      · have ha2 : a ^ 2 = 2 * b := sub_eq_zero.mp hab
        rcases sq_eq_one_iff.mp (by linear_combination -(b * ha2) - hdvd.2 : b ^ 2 = 1) with
          rfl | rfl
        · exact hnsq2 ⟨a, by linear_combination -ha2⟩
        · exact hnsqm2 ⟨a, by linear_combination -ha2⟩

section AnyCyclic

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

private lemma no_twisted_root_of_irreducible_X_pow_four_add_one (h2 : (2 : K) ≠ 0)
    (hirr : Irreducible (Polynomial.X ^ 4 + 1 : K[X])) {σ : L ≃ₐ[K] L}
    (hσ : ∀ τ : L ≃ₐ[K] L, τ ∈ Subgroup.zpowers σ) (h2dvd : 2 ∣ Module.finrank K L)
    {r : ℕ} {η : L} (hpow : η ^ (2 ^ r) = 1) (hση : σ η = -η⁻¹) : False := by
  have hnsq1 : ¬ IsSquare (-1 : K) := (irreducible_X_pow_four_add_one_iff.mp hirr).1
  have hη0 : η ≠ 0 := by rintro rfl; rw [zero_pow (by positivity)] at hpow; exact zero_ne_one hpow
  have hmem_L2 : η ∈ fixedSubfield K L σ 2 := by
    rw [mem_fixedSubfield_iff]
    calc (σ ^ 2) η = σ (σ η) := by simp [sq, AlgEquiv.mul_apply]
      _ = -(-η⁻¹)⁻¹ := by rw [hση, map_neg, map_inv₀, hση]
      _ = η := by rw [neg_inv, neg_neg, inv_inv]
  obtain ⟨s, _, hord_η⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hpow)
  rcases lt_or_ge s 3 with hs | hs
  · interval_cases s
    · have h1 : η = 1 := orderOf_eq_one_iff.mp (by simpa using hord_η)
      exact eq_one_or_neg_one_contra h2 (by rw [h1, one_pow]) hση
    · exact eq_one_or_neg_one_contra h2 (by rw [← pow_one 2, ← hord_η, pow_orderOf_eq_one]) hση
    · have h4 : η ^ 4 = 1 := by have hp := pow_orderOf_eq_one η; rwa [hord_η] at hp
      have hsq_ne : η ^ 2 ≠ 1 := fun hsq1 ↦ by
        have hd := orderOf_dvd_of_pow_eq_one hsq1; rw [hord_η] at hd; omega
      have hsq_m1 : η ^ 2 = -1 :=
        (sq_eq_one_iff.mp (by rw [← pow_mul, h4] : (η ^ 2) ^ 2 = 1)).resolve_left hsq_ne
      have hfix : σ η = η := by
        calc σ η = -η⁻¹ := hση
          _ = η ^ 2 * η⁻¹ := by rw [hsq_m1]; ring
          _ = η := by rw [sq, mul_assoc, mul_inv_cancel₀ hη0, mul_one]
      have hmem_bot : η ∈ (⊥ : IntermediateField K L) := by
        rw [← IsGalois.fixedField_fixingSubgroup (⊥ : IntermediateField K L)]
        intro τ; obtain ⟨z, hz⟩ := hσ τ.1; change τ.1 η = η; rw [← hz]
        exact (IntermediateField.mem_fixedField_zpowers_iff σ η).mpr hfix ⟨σ ^ z, ⟨z, rfl⟩⟩
      obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hmem_bot
      exact hnsq1 ⟨c, (algebraMap K L).injective (by
        rw [map_mul, hc, ← sq, hsq_m1, map_neg, map_one])⟩
  · have h8 : (η ^ (2 ^ (s - 3))) ^ 8 = 1 := by
      rw [← pow_mul η (2 ^ (s - 3)) 8, show 2 ^ (s - 3) * 8 = 2 ^ s by
        rw [show (8 : ℕ) = 2 ^ 3 from rfl, ← pow_add, Nat.sub_add_cancel hs],
        ← hord_η, pow_orderOf_eq_one]
    have h4_ne : (η ^ (2 ^ (s - 3))) ^ 4 ≠ 1 := fun h4 ↦ by
      rw [← pow_mul η (2 ^ (s - 3)) 4, show 2 ^ (s - 3) * 4 = 2 ^ (s - 1) by
        rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_add]; congr 1; omega] at h4
      have hd := orderOf_dvd_of_pow_eq_one h4; rw [hord_η] at hd
      have hle := Nat.le_of_dvd (pow_pos two_pos _) hd
      have hlt : 2 ^ (s - 1) < 2 ^ s := Nat.pow_lt_pow_right (by decide) (by omega)
      omega
    have hζ4_raw : (η ^ (2 ^ (s - 3))) ^ 4 = -1 :=
      (sq_eq_one_iff.mp (by rw [← pow_mul, h8] : ((η ^ (2 ^ (s - 3))) ^ 4) ^ 2 = 1)).resolve_left
        h4_ne
    let ζL2 : fixedSubfield K L σ 2 :=
      ⟨η ^ (2 ^ (s - 3)), pow_mem hmem_L2 (2 ^ (s - 3))⟩
    have haeval : Polynomial.aeval ζL2 (Polynomial.X ^ 4 + 1 : K[X]) = 0 := by
      apply (algebraMap (fixedSubfield K L σ 2) L).injective
      have hmap : algebraMap (fixedSubfield K L σ 2) L
          (Polynomial.aeval ζL2 (Polynomial.X ^ 4 + 1 : K[X])) =
          (η ^ (2 ^ (s - 3))) ^ 4 + 1 := by
        simp [ζL2]
      rw [hmap, hζ4_raw, neg_add_cancel, map_zero]
    have hdvd : minpoly K ζL2 ∣ (Polynomial.X ^ 4 + 1 : K[X]) := minpoly.dvd K ζL2 haeval
    have hfin2 : Module.finrank K (fixedSubfield K L σ 2) = 2 :=
      finrank_fixedSubfield_of_dvd hσ two_pos h2dvd
    have : FiniteDimensional K (fixedSubfield K L σ 2) :=
      IntermediateField.finiteDimensional_left _
    have hle2 : (minpoly K ζL2).natDegree ≤ 2 :=
      (minpoly.natDegree_le (A := K) (B := fixedSubfield K L σ 2) ζL2).trans_eq hfin2
    have hint : IsIntegral K ζL2 := Algebra.IsIntegral.isIntegral ζL2
    have hpos : 0 < (minpoly K ζL2).natDegree := minpoly.natDegree_pos hint
    obtain ⟨q, hq⟩ := hdvd
    rcases hirr.isUnit_or_isUnit hq with hu | hu
    · have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
    · have hq0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      have hdeg4 : (Polynomial.X ^ 4 + 1 : K[X]).natDegree = 4 := by simp
      have hq_ne : q ≠ 0 := fun h ↦ by rw [h, mul_zero] at hq; exact hirr.ne_zero hq
      have := hq ▸ Polynomial.natDegree_mul (minpoly.ne_zero hint) hq_ne; omega

/-- **Decomposition of $A^1$ when $X^4 + 1$ is irreducible (Remark 4.6 Part 2)**. -/
theorem skewSubspace_decomp_of_irreducible_X_pow_four_add_one (h2 : (2 : K) ≠ 0)
    (hirr : Irreducible (Polynomial.X ^ 4 + 1 : K[X])) {α k : ℕ}
    (hα : 2 ≤ α) (hk : Odd k) (hn : Module.finrank K L = 2 ^ α * k) {σ : L ≃ₐ[K] L}
    (hσ : ∀ τ : L ≃ₐ[K] L, τ ∈ Subgroup.zpowers σ) :
    HasSkewSubspaceConstRankDecomp K L σ α k := by
  have h2dvd : 2 ∣ Module.finrank K L := by
    have hp : 2 ^ α = 2 * 2 ^ (α - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [hn, hp, mul_assoc]; exact dvd_mul_right 2 _
  exact skewSubspace_decomp_of_no_twisted_root h2 hα hk hn hσ fun _ _ _ _ hpow hση ↦
    no_twisted_root_of_irreducible_X_pow_four_add_one h2 hirr hσ h2dvd hpow hση

private lemma not_isSquare_of_odd_finrank {F E : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] (hodd : Odd (Module.finrank F E)) {a : F} (ha : ¬ IsSquare a) :
    ¬ IsSquare (algebraMap F E a) := by
  rintro ⟨y, hy⟩
  have hdvd : minpoly F y ∣ Polynomial.X ^ 2 - Polynomial.C a :=
    minpoly.dvd F y (by simp [Polynomial.aeval_def, sq, ← hy])
  have hdeg_le : (minpoly F y).natDegree ≤ 2 :=
    (Polynomial.natDegree_le_of_dvd hdvd
      (Polynomial.Monic.ne_zero (Polynomial.monic_X_pow_sub_C a (by decide)))).trans (by simp)
  have hint : IsIntegral F y := Algebra.IsIntegral.isIntegral y
  have hpos : 0 < (minpoly F y).natDegree := minpoly.natDegree_pos hint
  have hdvd_fin : (minpoly F y).natDegree ∣ Module.finrank F E := by
    rw [← IntermediateField.adjoin.finrank hint]
    exact ⟨Module.finrank (IntermediateField.adjoin F {y}) E,
      (Module.finrank_mul_finrank F (IntermediateField.adjoin F {y}) E).symm⟩
  have hdeg1 : (minpoly F y).natDegree = 1 := by
    rcases (by omega : (minpoly F y).natDegree = 1 ∨ (minpoly F y).natDegree = 2) with h1 | h2
    · exact h1
    · exact False.elim ((Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr (h2 ▸ hdvd_fin))) hodd)
  obtain ⟨c, hc⟩ := minpoly.natDegree_eq_one_iff.mp hdeg1
  exact ha ⟨c, (algebraMap F E).injective (by rw [map_mul, hc, ← hy])⟩

/-- Over any field $F$ with `Irreducible (X ^ 4 + 1 : F[X])`, $X^4 + 1$ remains irreducible over
any odd-degree extension $E / F$. -/
theorem irreducible_X_pow_four_add_one_of_odd_finrank {F E : Type*} [Field F] [Field E]
    [Algebra F E] [FiniteDimensional F E] (hirr : Irreducible (Polynomial.X ^ 4 + 1 : F[X]))
    (hodd : Odd (Module.finrank F E)) :
    Irreducible (Polynomial.X ^ 4 + 1 : E[X]) := by
  obtain ⟨h1, h2', hm2⟩ := irreducible_X_pow_four_add_one_iff.mp hirr
  rw [irreducible_X_pow_four_add_one_iff]
  refine ⟨by simpa using not_isSquare_of_odd_finrank hodd h1, ?_, ?_⟩
  · have h := not_isSquare_of_odd_finrank hodd h2'; rwa [map_ofNat] at h
  · have h := not_isSquare_of_odd_finrank hodd hm2; rwa [map_neg, map_ofNat] at h

/-- **Corollary 4.4 (repaired) under irreducibility of $X^4 + 1$ over $L_i$**. -/
theorem skewSubspace_pow_decomp_of_irreducible_X_pow_four_add_one (h2 : (2 : K) ≠ 0)
    {σ : L ≃ₐ[K] L} (hσ : ∀ τ : L ≃ₐ[K] L, τ ∈ Subgroup.zpowers σ)
    {i β k' : ℕ} (hβ : 2 ≤ β) (hk' : Odd k') (hord : orderOf (σ ^ i) = 2 ^ β * k')
    (hirr : Irreducible (Polynomial.X ^ 4 + 1 : (fixedSubfield K L σ i)[X])) :
    HasSkewSubspacePowConstRankDecomp K L σ i β k' := by
  have : FiniteDimensional (fixedSubfield K L σ i) L :=
    IntermediateField.finiteDimensional_right _
  have : IsGalois (fixedSubfield K L σ i) L :=
    IntermediateField.isGalois_fixedField (Subgroup.zpowers (σ ^ i))
  have h2dvd : 2 ∣ Module.finrank (fixedSubfield K L σ i) L := by
    have hp : 2 ^ β = 2 * 2 ^ (β - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [finrank_fixedSubfield_top, hord, hp, mul_assoc]; exact dvd_mul_right 2 _
  refine skewSubspace_pow_decomp_of_no_twisted_root h2 hσ hβ hk' hord fun _ _ _ _ hpow hση ↦ ?_
  exact no_twisted_root_of_irreducible_X_pow_four_add_one (two_ne_zero_fixedSubfield h2 σ i)
    hirr (zpowers_toFixedField_mem σ i) h2dvd hpow
    ((AlgEquiv.toFixedFieldAlgEquiv_apply (σ ^ i) _).trans hση)

/-- **Corollary 4.5 when $X^4 + 1$ is irreducible (`n = 4 * k`, `k` odd)**. -/
theorem altSubmodule_decomp_of_irreducible_X_pow_four_add_one (h2 : (2 : K) ≠ 0)
    (hirr : Irreducible (Polynomial.X ^ 4 + 1 : K[X])) {k : ℕ} (hk : Odd k)
    (hn : Module.finrank K L = 4 * k) {σ : L ≃ₐ[K] L}
    (hσ : ∀ τ : L ≃ₐ[K] L, τ ∈ Subgroup.zpowers σ) :
    HasAltConstRankDecomp K L σ := by
  refine altSubmodule_decomp_of_pow_decomp ⟨2 * k, by rw [hn]; ring⟩ hσ fun i ↦ ?_
  set m := orderOf (σ ^ (i.1 : ℕ))
  have hm_pos : 0 < m := orderOf_pos _
  have hdvd_ord : m ∣ Module.finrank K L := by
    have hord_σ : orderOf σ = Module.finrank K L := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hσ, IsGalois.card_aut_eq_finrank]
    exact hord_σ ▸ orderOf_pow_dvd (i.1 : ℕ)
  have hodd_Li : Odd (Module.finrank K (fixedSubfield K L σ (i.1 : ℕ))) := by
    rw [finrank_fixedSubfield]
    obtain ⟨c, hc⟩ := i.2; obtain ⟨d, hd⟩ := hdvd_ord
    have hcd : c * d = k := Nat.mul_left_cancel (by decide : 0 < 4)
      (by rw [← mul_assoc, ← hc, ← hd, hn])
    have hd_eq : Module.finrank K L / m = d := by rw [hd, Nat.mul_div_cancel_left _ hm_pos]
    rw [hd_eq]
    rcases Nat.even_or_odd d with ⟨e, rfl⟩ | hd_odd
    · exact False.elim ((Nat.not_odd_iff_even.mpr ⟨c * e, by rw [← hcd]; ring⟩) hk)
    · exact hd_odd
  have : FiniteDimensional K (fixedSubfield K L σ (i.1 : ℕ)) :=
    IntermediateField.finiteDimensional_left _
  exact skewSubspace_pow_decomp_of_irreducible_X_pow_four_add_one h2 hσ
    (two_le_factorization_two_of_four_dvd hm_pos i.2) (odd_ordCompl_two hm_pos)
    (Nat.ordProj_mul_ordCompl_eq_self m 2).symm
    (irreducible_X_pow_four_add_one_of_odd_finrank hirr hodd_Li)

end AnyCyclic

end IrreducibleXPowFourAddOne

/-! ### 4. Number-Field Construction and Theorem B -/

section TheoremBNumberField

universe u

/-- **Cyclic Galois extension of a number field avoiding $\sqrt{-1}$**: for every algebraic number
field $K$ with $-1 \notin K^2$ and every $n \ge 1$, there exists a finite cyclic Galois extension
$L / K$ of degree $n$ with $\neg \mathrm{IsSquare}\;(-1 : L)$. -/
theorem exists_cyclic_galois_not_isSquare_neg_one_of_numberField
    (K : Type u) [Field K] [NumberField K] (hnsq : ¬ IsSquare (-1 : K)) {n : ℕ} (hn : 0 < n) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : FiniteDimensional K L) (_ : IsGalois K L)
      (σ : L ≃ₐ[K] L), Module.finrank K L = n ∧
        (∀ τ : L ≃ₐ[K] L, τ ∈ Subgroup.zpowers σ) ∧ ¬ IsSquare (-1 : L) := by
  let Ki := CyclotomicField 4 K
  have : NeZero ((4 : ℕ) : K) := ⟨by norm_num⟩
  have : IsCyclotomicExtension {4} K Ki := CyclotomicField.isCyclotomicExtension 4 K
  have : FiniteDimensional K Ki := IsCyclotomicExtension.finiteDimensional {4} K Ki
  have : IsGalois K Ki := IsCyclotomicExtension.isGalois {4} K Ki
  have : NumberField Ki := NumberField.of_module_finite K Ki
  obtain ⟨p, hpgt, hp_prime, hp_mod⟩ := Nat.forall_exists_prime_gt_and_modEq
    (NumberField.discr Ki).natAbs hn.ne' (Nat.coprime_one_left n)
  have : Fact p.Prime := ⟨hp_prime⟩
  have : NeZero p := ⟨hp_prime.ne_zero⟩
  have : NeZero ((p : ℕ) : Ki) := ⟨Nat.cast_ne_zero.mpr hp_prime.ne_zero⟩
  have hcop : ((NumberField.discr Ki).natAbs).Coprime p :=
    (hp_prime.coprime_iff_not_dvd.mpr fun hdvd ↦
      (Nat.le_of_dvd (Int.natAbs_pos.mpr (NumberField.discr_ne_zero Ki)) hdvd).not_gt hpgt).symm
  let M := CyclotomicField p Ki
  have : IsCyclotomicExtension {p} Ki M := CyclotomicField.isCyclotomicExtension p Ki
  have : FiniteDimensional Ki M := IsCyclotomicExtension.finiteDimensional {p} Ki M
  have : FiniteDimensional K M := FiniteDimensional.trans K Ki M
  have : IsGalois K M :=
    IsCyclotomicExtension.isGalois_of_isGalois_of_isCyclotomicExtension K Ki M {p}
  obtain ⟨ζ, hζ⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot Ki M (Set.mem_singleton p)
    hp_prime.ne_zero
  let e : (M ≃ₐ[K] M) ≃* (Ki ≃ₐ[K] Ki) × (ZMod p)ˣ :=
    IsCyclotomicExtension.galEquivProd K Ki M p hcop hζ
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord_g : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime hp_prime]
  have hn_dvd : n ∣ p - 1 := (Nat.modEq_iff_dvd' hp_prime.one_le).mp hp_mod.symm
  let H : Subgroup (ZMod p)ˣ := Subgroup.zpowers (g ^ n)
  have hH_idx : H.index = n := by
    have hidx := Subgroup.index_zpowers_zpow (eq_top_iff.mpr fun x _ ↦ hg x) (n : ℤ)
    rwa [zpow_natCast, Int.gcd_natCast_natCast, hord_g, Nat.gcd_eq_left hn_dvd] at hidx
  let P : Subgroup ((Ki ≃ₐ[K] Ki) × (ZMod p)ˣ) := (⊤ : Subgroup (Ki ≃ₐ[K] Ki)).prod H
  have hP_norm : P.Normal := ⟨by
    rintro ⟨a, b⟩ ⟨_, hb⟩ ⟨c, d⟩; exact ⟨trivial, by simpa [mul_comm d, mul_assoc] using hb⟩⟩
  let N : Subgroup (M ≃ₐ[K] M) := P.comap e.toMonoidHom
  have : N.Normal := hP_norm.comap e.toMonoidHom
  let L := IntermediateField.fixedField N
  have : FiniteDimensional K L := IntermediateField.finiteDimensional_left L
  have : IsGalois K L := IsGalois.of_fixedField_normal_subgroup N
  let φ : (M ≃ₐ[K] M) →* ((ZMod p)ˣ ⧸ H) :=
    (QuotientGroup.mk' H).comp ((MonoidHom.snd (Ki ≃ₐ[K] Ki) (ZMod p)ˣ).comp e.toMonoidHom)
  have hφ_surj : Function.Surjective φ := fun q ↦ by
    obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective H q
    exact ⟨e.symm (1, u), by simp [φ]⟩
  have hker : φ.ker = N := by
    ext τ
    have h1 : τ ∈ φ.ker ↔ (e τ).2 ∈ H := by
      rw [MonoidHom.mem_ker]; simp [φ, QuotientGroup.eq_one_iff]
    exact h1.trans ⟨fun h ↦ ⟨trivial, h⟩, fun h ↦ h.2⟩
  have eGal : (L ≃ₐ[K] L) ≃* ((ZMod p)ˣ ⧸ H) :=
    (IsGalois.normalAutEquivQuotient N).symm.trans
      ((QuotientGroup.quotientMulEquivOfEq hker.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj))
  have : IsCyclic ((ZMod p)ˣ ⧸ H) :=
    isCyclic_of_surjective (QuotientGroup.mk' H) (QuotientGroup.mk'_surjective H)
  have : IsCyclic (L ≃ₐ[K] L) := isCyclic_of_surjective eGal.symm eGal.symm.surjective
  obtain ⟨σ, hσ⟩ := IsCyclic.exists_generator (α := L ≃ₐ[K] L)
  have hfinL : Module.finrank K L = n := by
    rw [← IsGalois.card_aut_eq_finrank K L, Nat.card_congr eGal.toEquiv,
      ← Subgroup.index_eq_card, hH_idx]
  have hnsqL : ¬ IsSquare (-1 : L) := by
    rintro ⟨z, hz⟩
    have hz2M : (z : M) ^ 2 = -1 := by
      have h := congrArg (algebraMap L M) hz; simpa [sq] using h.symm
    obtain ⟨i4, hi4⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot K Ki (Set.mem_singleton 4)
      (by decide)
    have hi4_sq : i4 ^ 2 = -1 := by
      have h2ne : i4 ^ 2 ≠ 1 := fun h2 ↦ by have := hi4.dvd_of_pow_eq_one 2 h2; omega
      exact (sq_eq_one_iff.mp (by rw [← pow_mul, hi4.pow_eq_one] : (i4 ^ 2) ^ 2 = 1)).resolve_left
        h2ne
    have hdiff : ((z : M) - algebraMap Ki M i4) * ((z : M) + algebraMap Ki M i4) = 0 := by
      have hiM : (algebraMap Ki M i4) ^ 2 = -1 := by rw [← map_pow, hi4_sq, map_neg, map_one]
      linear_combination hz2M - hiM
    obtain ⟨y, hy⟩ : ∃ y : Ki, algebraMap Ki M y = (z : M) := by
      rcases mul_eq_zero.mp hdiff with h1 | h2
      · exact ⟨i4, (sub_eq_zero.mp h1).symm⟩
      · exact ⟨-i4, by rw [map_neg]; exact (eq_neg_of_add_eq_zero_left h2).symm⟩
    have hfix_Ki : ∀ τ : Ki ≃ₐ[K] Ki, τ y = y := fun τ ↦ by
      let ρ : M ≃ₐ[K] M := e.symm (τ, 1)
      have hρN : ρ ∈ N := ⟨trivial, by simp [ρ]⟩
      have hρz : ρ (z : M) = (z : M) := z.2 ⟨ρ, hρN⟩
      have hres : ρ.restrictNormal Ki = τ :=
        IsCyclotomicExtension.restrictNormal_galEquivProd_symm K Ki M p hcop hζ (τ, 1)
      apply (algebraMap Ki M).injective
      calc algebraMap Ki M (τ y) = algebraMap Ki M ((ρ.restrictNormal Ki) y) := by rw [hres]
        _ = ρ (algebraMap Ki M y) := AlgEquiv.restrictNormal_commutes ρ Ki y
        _ = (z : M) := by rw [hy, hρz]
        _ = algebraMap Ki M y := hy.symm
    have hy_bot : y ∈ (⊥ : IntermediateField K Ki) := by
      rw [← IsGalois.fixedField_fixingSubgroup (⊥ : IntermediateField K Ki)]
      exact fun τ ↦ hfix_Ki τ.1
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hy_bot
    apply hnsq ⟨c, (algebraMap K M).injective ?_⟩
    calc algebraMap K M (-1) = -1 := by rw [map_neg, map_one]
      _ = (z : M) ^ 2 := hz2M.symm
      _ = (algebraMap K M c) ^ 2 := by
        rw [← hy, ← hc, ← IsScalarTower.algebraMap_apply K Ki M]
      _ = algebraMap K M (c * c) := by rw [sq, map_mul]
  exact ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, σ, hfinL, hσ, hnsqL⟩

/-- **Theorem B (with Corollaries 4.4 and 4.5)**: for every algebraic number field $K$ with
$\neg \mathrm{IsSquare}\;(-1 : K)$ and every $n = 2^\alpha k$ ($\alpha \ge 2$, $k$ odd), there
exists a cyclic Galois extension $L / K$ of degree $n$ with $\mathrm{Gal}(L / K) = \langle \sigma
\rangle$ and $\neg \mathrm{IsSquare}\;(-1 : L)$ satisfying the decompositions of Theorem B,
repaired Corollary 4.4, and Corollary 4.5. -/
theorem exists_cyclic_skewSubspace_decomp_of_numberField
    (K : Type u) [Field K] [NumberField K] (hnsq : ¬ IsSquare (-1 : K))
    {α k : ℕ} (hα : 2 ≤ α) (hk : Odd k) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : FiniteDimensional K L) (_ : IsGalois K L)
      (σ : L ≃ₐ[K] L), Module.finrank K L = 2 ^ α * k ∧
        (∀ τ : L ≃ₐ[K] L, τ ∈ Subgroup.zpowers σ) ∧ ¬ IsSquare (-1 : L) ∧
        HasSkewSubspaceConstRankDecomp K L σ α k ∧
        (∀ i β k', 2 ≤ β → Odd k' → orderOf (σ ^ i) = 2 ^ β * k' →
          HasSkewSubspacePowConstRankDecomp K L σ i β k') ∧
        HasAltConstRankDecomp K L σ := by
  have hn_pos : 0 < 2 ^ α * k := Nat.mul_pos (pow_pos two_pos α) hk.pos
  obtain ⟨L, _, _, _, _, σ, hfin, hσ, hnsqL⟩ :=
    exists_cyclic_galois_not_isSquare_neg_one_of_numberField K hnsq hn_pos
  have h2K : (2 : K) ≠ 0 := by norm_num
  have heven : Even (Module.finrank K L) := by
    have hp : 2 ^ α = 2 * 2 ^ (α - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [hfin, hp, mul_assoc]; exact even_two_mul _
  exact ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, σ, hfin, hσ, hnsqL,
    skewSubspace_decomp_of_not_isSquare_neg_one h2K hα hk hfin hσ hnsqL,
    fun i β k' hβ hk' hord ↦
      skewSubspace_pow_decomp_of_not_isSquare_neg_one h2K hσ hnsqL hβ hk' hord,
    altSubmodule_decomp_of_not_isSquare_neg_one h2K heven hσ hnsqL⟩

/-- **Concrete witness for the Corollary 4.4 counterexample over $\mathbb{Q}$**: there exists a
cyclic Galois extension $L / \mathbb{Q}$ of degree $8$ with $\neg \mathrm{IsSquare}\;(-1 : L)$ on
which compiled Corollary 4.4's `n - 2 = 6` rank and `n / 2^2 = 2` dimension formulas fail at
$i = 2$. -/
theorem exists_cyclic_eight_over_rat_not_compiled_corollary44 :
    ∃ (L : Type) (_ : Field L) (_ : Algebra ℚ L) (_ : FiniteDimensional ℚ L) (_ : IsGalois ℚ L)
      (σ : L ≃ₐ[ℚ] L),
      Module.finrank ℚ L = 8 ∧ (∀ τ : L ≃ₐ[ℚ] L, τ ∈ Subgroup.zpowers σ) ∧ ¬ IsSquare (-1 : L) ∧
      orderOf (σ ^ 2) = 2 ^ 2 * 1 ∧
      Module.finrank ℚ (skewSubspace ℚ L (σ ^ 2)) = 8 ∧
      (∀ f ∈ skewSubspace ℚ L (σ ^ 2), bilinRank (f : LinearMap.BilinForm ℚ L) ≠ 8 - 2) ∧
      ¬ ∃ V₁ V₂ E₁ : Submodule ℚ (LinearMap.BilinMap.altSubmodule ℚ L ℚ),
        DirectSum.IsInternal (Sum.elim
          (fun b : Bool ↦ (cond b V₁ V₂).comap (skewSubspace ℚ L (σ ^ 2)).subtype)
          (fun _ : Finset.Icc 1 (2 - 1) ↦ E₁.comap (skewSubspace ℚ L (σ ^ 2)).subtype)) ∧
        Module.finrank ℚ V₁ = 1 * (8 / orderOf (σ ^ 2)) ∧
        Module.finrank ℚ V₂ = 1 * (8 / orderOf (σ ^ 2)) ∧
        Module.finrank ℚ E₁ = 8 / 2 ^ 2 := by
  have hnsqQ : ¬ IsSquare (-1 : ℚ) := fun ⟨q, hq⟩ ↦ by nlinarith [sq_nonneg q]
  obtain ⟨L, _, _, _, _, σ, hfin, hσ, hnsqL⟩ :=
    exists_cyclic_galois_not_isSquare_neg_one_of_numberField ℚ hnsqQ (n := 8) (by decide)
  obtain ⟨h1, h2, h3, h4⟩ := not_exists_compiled_corollary44_decomp_of_finrank_eq_eight hσ hfin
  exact ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, σ,
    hfin, hσ, hnsqL, h1, h2, h3, h4⟩

end TheoremBNumberField

end Papers.arxiv_2310_03340
