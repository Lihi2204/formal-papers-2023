module

/- Source paper attribution (adapted work):
   Adapted from: Davi Castro-Silva, "Quasirandom additive sets and Cayley hypergraphs",
   arXiv:2305.03012 (v1), https://arxiv.org/abs/2305.03012. Copyright (c) 2023 Davi Castro-Silva,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the preprint; no endorsement by
   the original author is implied.
-/

public import Papers.arxiv_2305_03012.GowersUniformity

import PaperLib.Combinatorics.Additive.BoxNorm

/-!
# Linear Systems in Green–Tao Normal Form

This module develops $\{0, 1\}$-linear systems in Green–Tao $s$-normal form and proves the
generalized von Neumann bound (`abs_expect_prod_evalLinearForm_le_realGowersNorm` and
`abs_expect_prod_evalLinearForm_le_inf_realGowersNorm`) for Davi Castro-Silva,
*Quasirandom additive sets and Cayley hypergraphs* (`arXiv:2305.03012v1`), proved entirely under
standard Lean axioms:

1. **System support**: `systemSupport`, `systemSupport_def`, `mem_systemSupport`, and
   `subset_systemSupport`.
2. **Green–Tao $s$-normal form**: `IsInNormalForm`, `isInNormalForm_def`, `isInNormalForm_iff`, and
   `isInNormalForm_iff_of_one_lt_card`.
3. **Generalized von Neumann inequality**: `abs_expect_prod_evalLinearForm_le_realGowersNorm` and
   `abs_expect_prod_evalLinearForm_le_inf_realGowersNorm`.

## Main declarations

* `Papers.arxiv_2305_03012.systemSupport`, `Papers.arxiv_2305_03012.systemSupport_def`,
  `Papers.arxiv_2305_03012.mem_systemSupport`, `Papers.arxiv_2305_03012.subset_systemSupport`.
* `Papers.arxiv_2305_03012.IsInNormalForm`, `Papers.arxiv_2305_03012.isInNormalForm_def`,
  `Papers.arxiv_2305_03012.isInNormalForm_iff`,
  `Papers.arxiv_2305_03012.isInNormalForm_iff_of_one_lt_card`.
* `Papers.arxiv_2305_03012.abs_expect_prod_evalLinearForm_le_realGowersNorm`,
  `Papers.arxiv_2305_03012.abs_expect_prod_evalLinearForm_le_inf_realGowersNorm`.

## Source correspondence

* `unif_qsr.tex` (`arXiv:2305.03012v1`):
  * `systemSupport`: support $\mathrm{supp}(\Phi) = \bigcup_{\phi \in \Phi} \phi$ of a linear
    system.
  * `\label{lem:snormal}`: `IsInNormalForm`,
    `abs_expect_prod_evalLinearForm_le_realGowersNorm`,
    `abs_expect_prod_evalLinearForm_le_inf_realGowersNorm`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_03012

open Finset AddCommGroup
open scoped BigOperators

/-! ### Support and Green–Tao $s$-Normal Form -/

section NormalFormDefs

/-- Support $\mathrm{supp}(\Phi) = \bigcup_{\phi \in \Phi} \phi$ of a finite system of
$\{0, 1\}$-linear forms. -/
def systemSupport {V : Type*} [DecidableEq V] (Φ : Finset (Finset V)) : Finset V :=
  Φ.biUnion id

/-- Definitional unfolding of `systemSupport`. -/
lemma systemSupport_def {V : Type*} [DecidableEq V] (Φ : Finset (Finset V)) :
    systemSupport Φ = Φ.biUnion id := by rfl

/-- Membership characterization of `systemSupport`. -/
@[simp, grind =]
lemma mem_systemSupport {V : Type*} [DecidableEq V] {Φ : Finset (Finset V)} {v : V} :
    v ∈ systemSupport Φ ↔ ∃ φ ∈ Φ, v ∈ φ := by
  simp [systemSupport]

/-- Every constituent form $\phi \in \Phi$ is contained in `systemSupport Φ`. -/
lemma subset_systemSupport {V : Type*} [DecidableEq V] {Φ : Finset (Finset V)} {φ : Finset V}
    (hφ : φ ∈ Φ) : φ ⊆ systemSupport Φ :=
  fun _ hv ↦ mem_systemSupport.mpr ⟨φ, hφ, hv⟩

/-- Green–Tao $s$-normal form for a system $\Phi$ of $\{0, 1\}$-linear forms: every $\phi \in \Phi$
contains a nonempty subset $\sigma \subseteq \phi$ of size at most $s + 1$ not contained in any
other $\psi \in \Phi \setminus \{\phi\}$. -/
def IsInNormalForm {V : Type*} (s : ℕ) (Φ : Finset (Finset V)) : Prop :=
  ∀ φ ∈ Φ, ∃ σ ⊆ φ, σ.Nonempty ∧ #σ ≤ s + 1 ∧ ∀ ψ ∈ Φ, ψ ≠ φ → ¬ σ ⊆ ψ

/-- Definitional unfolding of `IsInNormalForm`. -/
lemma isInNormalForm_def {V : Type*} (s : ℕ) (Φ : Finset (Finset V)) :
    IsInNormalForm s Φ =
      (∀ φ ∈ Φ, ∃ σ ⊆ φ, σ.Nonempty ∧ #σ ≤ s + 1 ∧ ∀ ψ ∈ Φ, ψ ≠ φ → ¬ σ ⊆ ψ) := by rfl

/-- Characterization of `IsInNormalForm`. -/
@[simp, grind =]
lemma isInNormalForm_iff {V : Type*} {s : ℕ} {Φ : Finset (Finset V)} :
    IsInNormalForm s Φ ↔
      ∀ φ ∈ Φ, ∃ σ ⊆ φ, σ.Nonempty ∧ #σ ≤ s + 1 ∧ ∀ ψ ∈ Φ, ψ ≠ φ → ¬ σ ⊆ ψ := by
  exact Iff.rfl

/-- Whenever $|\Phi| > 1$, the nonemptiness condition $\sigma \ne \emptyset$ in `IsInNormalForm` is
automatic because $\emptyset \subseteq \psi$ for any $\psi \in \Phi \setminus \{\phi\}$. -/
theorem isInNormalForm_iff_of_one_lt_card {V : Type*} {s : ℕ} {Φ : Finset (Finset V)}
    (hcard : 1 < #Φ) :
    IsInNormalForm s Φ ↔
      ∀ φ ∈ Φ, ∃ σ ⊆ φ, #σ ≤ s + 1 ∧ ∀ ψ ∈ Φ, ψ ≠ φ → ¬ σ ⊆ ψ := by
  refine ⟨fun h φ hφ ↦ ?_, fun h φ hφ ↦ ?_⟩
  · obtain ⟨σ, hσφ, _, hσc, hσu⟩ := h φ hφ
    exact ⟨σ, hσφ, hσc, hσu⟩
  · obtain ⟨σ, hσφ, hσc, hσu⟩ := h φ hφ
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp hcard
    have hex : ∃ ψ ∈ Φ, ψ ≠ φ := by
      by_cases h1 : a = φ
      · exact ⟨b, hb, fun h ↦ hab (h1.trans h.symm)⟩
      · exact ⟨a, ha, h1⟩
    obtain ⟨ψ, hψ, hne⟩ := hex
    have hne_empty : σ ≠ ∅ := fun he ↦ hσu ψ hψ hne (he ▸ empty_subset ψ)
    exact ⟨σ, hσφ, nonempty_iff_ne_empty.mpr hne_empty, hσc, hσu⟩

end NormalFormDefs

/-! ### Generalized von Neumann Inequality for Normal-Form Systems -/

section GeneralizedVonNeumann

private lemma boxNorm_comp_sum_eq_realGowersNorm {r : ℕ} (hr : 1 ≤ r)
    {G : Type*} [AddCommGroup G] [Fintype G] (h : G → ℝ) :
    Finset.boxNorm (fun z : Fin r → G ↦ (h (∑ i : Fin r, z i) : ℂ)) = realGowersNorm r h := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  let g : (Fin r → G) → ℂ := fun z ↦ (h (∑ i : Fin r, z i) : ℂ)
  have havg : (Finset.boxNormAvg g).re = realGowersDiag r h := by
    have hconj (z₀ z₁ : Fin r → G) (ω : Fin r → Bool) :
        (if Odd #(univ.filter fun i : Fin r ↦ ω i = true)
          then starRingEnd ℂ (g fun i ↦ if ω i then z₁ i else z₀ i)
          else g fun i ↦ if ω i then z₁ i else z₀ i) =
          ((h (∑ i : Fin r, if ω i then z₁ i else z₀ i) : ℝ) : ℂ) := by
      split_ifs <;> simp [g]
    have hshift (z₀ u : Fin r → G) (ω : Fin r → Bool) :
        (∑ i : Fin r, if ω i then (z₀ + u) i else z₀ i) =
          (∑ i : Fin r, z₀ i) + cubeShift ω u := by
      rw [cubeShift_def, ← sum_add_distrib]
      refine sum_congr rfl fun i _ ↦ ?_
      cases ω i <;> simp [Pi.add_apply]
    have hinner (z₀ : Fin r → G) :
        (∑ z₁ : Fin r → G, ∏ ω : Fin r → Bool,
          ((h (∑ i : Fin r, if ω i then z₁ i else z₀ i) : ℝ) : ℂ)) =
          ∑ u : Fin r → G, ∏ ω : Fin r → Bool,
            ((h ((∑ i : Fin r, z₀ i) + cubeShift ω u) : ℝ) : ℂ) :=
      (Fintype.sum_equiv (Equiv.addLeft z₀)
        (fun u ↦ ∏ ω : Fin r → Bool, ((h ((∑ i : Fin r, z₀ i) + cubeShift ω u) : ℝ) : ℂ))
        (fun z₁ ↦ ∏ ω : Fin r → Bool, ((h (∑ i : Fin r, if ω i then z₁ i else z₀ i) : ℝ) : ℂ))
        fun u ↦ prod_congr rfl fun ω _ ↦ by
          change ((h ((∑ i, z₀ i) + cubeShift ω u) : ℝ) : ℂ) =
            ((h (∑ i, if ω i = true then z₀ i + u i else z₀ i) : ℝ) : ℂ)
          rw [← hshift z₀ u ω]; rfl).symm
    have hbox : Finset.boxNormAvg g = ((realGowersDiag r h : ℝ) : ℂ) := by
      rw [Finset.boxNormAvg_def]
      simp_rw [hconj, hinner]
      have hre_eq :
          realGowersDiag r h =
            ((Fintype.card (Fin r → G) : ℝ) ^ 2)⁻¹ *
              ∑ z₀ : Fin r → G, ∑ u : Fin r → G,
                ∏ ω : Fin r → Bool, h ((∑ i : Fin r, z₀ i) + cubeShift ω u) := by
        rw [realGowersDiag_def,
          ← expect_sum_fin_eq_expect hr (fun x ↦ 𝔼 u : Fin r → G, ∏ ω, h (x + cubeShift ω u)),
          Fintype.expect_eq_sum_div_card]
        simp_rw [Fintype.expect_eq_sum_div_card, ← sum_div]
        ring
      rw [hre_eq]
      push_cast
      rfl
    rw [hbox, Complex.ofReal_re]
  rw [Finset.boxNorm_def, havg, Fintype.card_fin, realGowersNorm_def, one_div]

private def splitSubsetEquiv {V : Type*} [Fintype V] [DecidableEq V]
    {r : ℕ} {σ : Finset V} (eσ : Fin r ≃ ↥σ) (G : Type*) :
    ((Fin r → G) × (↥(univ \ σ) → G)) ≃ (V → G) where
  toFun p v :=
    if hv : v ∈ σ then p.1 (eσ.symm ⟨v, hv⟩) else p.2 ⟨v, mem_sdiff.mpr ⟨mem_univ v, hv⟩⟩
  invFun x := (fun i ↦ x (eσ i).1, fun u ↦ x u.1)
  left_inv p := by
    ext i
    · simp [(eσ i).2]
    · have hu : i.1 ∉ σ := (mem_sdiff.mp i.2).2
      simp [hu]
  right_inv x := by
    ext v
    by_cases hv : v ∈ σ <;> simp [hv]

/-- **Green–Tao $s$-normal form inequality**: if $\Phi$ is a system of $\{0, 1\}$-linear forms in
$s$-normal form and $|f_\phi| \le 1$ for all $\phi \in \Phi$, then for every $\phi_0 \in \Phi$,
$\bigl|\mathbb{E}_{x \in G^V} \prod_{\phi \in \Phi} f_\phi(\phi(x))\bigr| \le
\|f_{\phi_0}\|_{U^{s+1}}$. -/
theorem abs_expect_prod_evalLinearForm_le_realGowersNorm
    {V G : Type*} [Fintype V] [DecidableEq V] [AddCommGroup G] [Fintype G]
    {s : ℕ} {Φ : Finset (Finset V)} (hΦ : IsInNormalForm s Φ)
    {f : Finset V → G → ℝ} (hf : ∀ φ ∈ Φ, ∀ z, |f φ z| ≤ 1)
    {φ₀ : Finset V} (hφ₀ : φ₀ ∈ Φ) :
    |𝔼 x : V → G, ∏ φ ∈ Φ, f φ (evalLinearForm φ x)| ≤ realGowersNorm (s + 1) (f φ₀) := by
  classical
  obtain ⟨σ, hσφ₀, hσne, hσle, hσuniq⟩ := hΦ φ₀ hφ₀
  set r := #σ
  have hr1 : 1 ≤ r := card_pos.mpr hσne
  have : Nonempty (Fin r) := ⟨⟨0, hr1⟩⟩
  let eσ : Fin r ≃ ↥σ := σ.equivFin.symm
  let eV := splitSubsetEquiv eσ G
  have hsplit :
      (𝔼 x : V → G, ∏ φ ∈ Φ, f φ (evalLinearForm φ x)) =
        𝔼 w : ↥(univ \ σ) → G, 𝔼 z : Fin r → G,
          ∏ φ ∈ Φ, f φ (evalLinearForm φ (eV (z, w))) := by
    rw [← Fintype.expect_equiv eV
      (fun p ↦ ∏ φ ∈ Φ, f φ (evalLinearForm φ (eV p)))
      (fun x ↦ ∏ φ ∈ Φ, f φ (evalLinearForm φ x)) (fun _ ↦ rfl),
      ← univ_product_univ, expect_product, expect_comm]
  rw [hsplit]
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty fun w _ ↦ ?_)
  have hmiss (ψ : ↥(Φ.erase φ₀)) : ∃ i : Fin r, (eσ i).1 ∉ ψ.1 := by
    have hnot : ¬ σ ⊆ ψ.1 := hσuniq ψ.1 (mem_of_mem_erase ψ.2) (ne_of_mem_erase ψ.2)
    obtain ⟨v, hvσ, hvψ⟩ := not_subset.mp hnot
    exact ⟨eσ.symm ⟨v, hvσ⟩, by simpa using hvψ⟩
  let mIdx : ↥(Φ.erase φ₀) → Fin r := fun ψ ↦ (hmiss ψ).choose
  have hmIdx (ψ : ↥(Φ.erase φ₀)) : (eσ (mIdx ψ)).1 ∉ ψ.1 := (hmiss ψ).choose_spec
  let Ψ : Fin r → (Fin r → G) → ℂ := fun i z ↦
    ∏ ψ ∈ univ.filter (fun ψ : ↥(Φ.erase φ₀) ↦ mIdx ψ = i),
      (f ψ.1 (evalLinearForm ψ.1 (eV (z, w))) : ℂ)
  have hΨ_norm (i : Fin r) (z : Fin r → G) : ‖Ψ i z‖ ≤ 1 := by
    rw [norm_prod]
    exact prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun ψ _ ↦ by
      simpa [Complex.norm_real, Real.norm_eq_abs] using
        hf ψ.1 (mem_of_mem_erase ψ.2) _
  have hΨ_indep (i : Fin r) (z z' : Fin r → G) (hz : ∀ j ≠ i, z j = z' j) : Ψ i z = Ψ i z' := by
    refine prod_congr rfl fun ψ hψ ↦ ?_
    have hmi : mIdx ψ = i := (mem_filter.mp hψ).2
    congr 2
    rw [evalLinearForm_def, evalLinearForm_def]
    refine sum_congr rfl fun v hv ↦ ?_
    simp only [eV, splitSubsetEquiv, Equiv.coe_fn_mk]
    split_ifs with hvσ
    · refine hz (eσ.symm ⟨v, hvσ⟩) fun hji ↦ hmIdx ψ ?_
      have heq : eσ (mIdx ψ) = ⟨v, hvσ⟩ := by rw [hmi, ← hji, eσ.apply_symm_apply]
      exact (congrArg Subtype.val heq).symm ▸ hv
    · rfl
  let c : G := ∑ v ∈ φ₀ \ σ, eV (0, w) v
  have hφ₀_eval (z : Fin r → G) : evalLinearForm φ₀ (eV (z, w)) = (∑ i : Fin r, z i) + c := by
    rw [evalLinearForm_def, ← sum_sdiff hσφ₀, add_comm]
    congr 1
    · rw [← sum_attach σ (fun v ↦ eV (z, w) v)]
      exact (Fintype.sum_equiv eσ (fun i ↦ z i) (fun v : ↥σ ↦ eV (z, w) v.1) fun i ↦ by
        simp [eV, splitSubsetEquiv, (eσ i).2]).symm
    · refine sum_congr rfl fun v hv ↦ ?_
      have hvnot : v ∉ σ := (mem_sdiff.mp hv).2
      simp [eV, splitSubsetEquiv, hvnot]
  let g : (Fin r → G) → ℂ := fun z ↦ (translateOp c (f φ₀) (∑ i : Fin r, z i) : ℂ)
  have hprod_eq (z : Fin r → G) :
      (∏ i : Fin r, Ψ i z) * g z = ∏ φ ∈ Φ, (f φ (evalLinearForm φ (eV (z, w))) : ℂ) := by
    have hfib : (∏ i : Fin r, Ψ i z) =
        ∏ ψ ∈ Φ.erase φ₀, (f ψ (evalLinearForm ψ (eV (z, w))) : ℂ) := by
      have h1 := prod_fiberwise_of_maps_to (s := (univ : Finset ↥(Φ.erase φ₀))) (t := univ)
        (g := mIdx) (fun _ _ ↦ mem_univ _)
        (fun ψ : ↥(Φ.erase φ₀) ↦ (f ψ.1 (evalLinearForm ψ.1 (eV (z, w))) : ℂ))
      exact h1.trans (prod_coe_sort (Φ.erase φ₀)
        (fun ψ ↦ (f ψ (evalLinearForm ψ (eV (z, w))) : ℂ)))
    rw [hfib, mul_comm, show g z = (f φ₀ (evalLinearForm φ₀ (eV (z, w))) : ℂ) by
      simp [g, translateOp_apply, hφ₀_eval z]]
    exact mul_prod_erase Φ (fun φ ↦ (f φ (evalLinearForm φ (eV (z, w))) : ℂ)) hφ₀
  have hgvn := Finset.norm_avg_prod_le_boxNorm hΨ_norm hΨ_indep g
  have hlhs :
      ‖(Fintype.card (Fin r → G) : ℂ)⁻¹ * ∑ z : Fin r → G, (∏ i, Ψ i z) * g z‖ =
        |𝔼 z : Fin r → G, ∏ φ ∈ Φ, f φ (evalLinearForm φ (eV (z, w)))| := by
    simp_rw [hprod_eq, ← Complex.ofReal_prod]
    rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul, ← Complex.ofReal_sum,
      ← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      Complex.norm_real, Real.norm_eq_abs]
  rw [hlhs, boxNorm_comp_sum_eq_realGowersNorm hr1 (translateOp c (f φ₀)),
    realGowersNorm_translateOp] at hgvn
  exact hgvn.trans (realGowersNorm_mono hr1 hσle (f φ₀))

/-- Minimum-over-$\Phi$ form of the Green–Tao $s$-normal form inequality: for a nonempty system
$\Phi$ of $\{0, 1\}$-linear forms in $s$-normal form and $1$-bounded functions
$(f_\phi)_{\phi \in \Phi}$,
$\bigl|\mathbb{E}_{x \in G^V} \prod_{\phi \in \Phi} f_\phi(\phi(x))\bigr| \le
\min_{\phi \in \Phi} \|f_\phi\|_{U^{s+1}}$. -/
theorem abs_expect_prod_evalLinearForm_le_inf_realGowersNorm
    {V G : Type*} [Fintype V] [DecidableEq V] [AddCommGroup G] [Fintype G]
    {s : ℕ} {Φ : Finset (Finset V)} (hΦ : IsInNormalForm s Φ) (hΦne : Φ.Nonempty)
    {f : Finset V → G → ℝ} (hf : ∀ φ ∈ Φ, ∀ z, |f φ z| ≤ 1) :
    |𝔼 x : V → G, ∏ φ ∈ Φ, f φ (evalLinearForm φ x)| ≤
      Φ.inf' hΦne (fun φ ↦ realGowersNorm (s + 1) (f φ)) :=
  (le_inf'_iff hΦne _).mpr fun _ hφ ↦ abs_expect_prod_evalLinearForm_le_realGowersNorm hΦ hf hφ

end GeneralizedVonNeumann

end Papers.arxiv_2305_03012
