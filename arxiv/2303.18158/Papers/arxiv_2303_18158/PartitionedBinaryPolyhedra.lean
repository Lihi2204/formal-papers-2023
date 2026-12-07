/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soroosh Shafiee, Fatma Kılınç-Karzan,
   "Constrained Optimization of Rank-One Functions with Indicator Variables", arXiv:2303.18158
   (v2), https://arxiv.org/abs/2303.18158. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_18158.BinaryPolyhedra

/-!
# Partitioned Lifted Binary Polyhedra (`arxiv-2303.18158`)

This module formalizes the partitioned lifted binary set $\Delta_p(\mathcal{Z})$ and its
single-block fiber slices from Soroosh Shafiee and Fatma Kılınç-Karzan
(`sections/application.tex` and
`sections/appendix.tex`), together with the compiling
counterexample and repaired Fourier–Motzkin theorem for `\label{lem:conv:Delta:p}`.

## Main declarations

- `Papers.arxiv_2303_18158.deltaPartition`, `Papers.arxiv_2303_18158.deltaPartition_def`,
  `Papers.arxiv_2303_18158.mem_deltaPartition_iff`, `Papers.arxiv_2303_18158.fiberSlice`,
  `Papers.arxiv_2303_18158.fiberSlice_def`, `Papers.arxiv_2303_18158.mem_fiberSlice_iff`:
  partitioned lifted binary set $\Delta_p$ and single-block fiber slices.
- `Papers.arxiv_2303_18158.erratum_lemmaA1_missing_simplex_sum`: compiling counterexample
  showing that eliminating block multipliers $\lambda \in \mathbb{R}^\kappa$ drops cross-block
  simplex inequalities $\sum_i c_i \le 1$.
- `Papers.arxiv_2303_18158.convexHull_deltaPartition_lifted`,
  `Papers.arxiv_2303_18158.convexHull_deltaPartition_of_fiberSlice_repr`,
  `Papers.arxiv_2303_18158.exists_deltaPartition_repr_witness`: lifted and Fourier–Motzkin
  projected convex-hull characterizations of $\mathrm{conv}(\Delta_p(\mathcal{Z}))$ and a
  non-degenerate two-block instantiation witness.

## Source correspondence

- `sections/application.tex` `\label{thm:general}` (l. 362) and `sections/appendix.tex`
  `\label{lem:conv:Delta:p}` (ll. 161–191): `Papers.arxiv_2303_18158.deltaPartition`,
  `Papers.arxiv_2303_18158.fiberSlice`,
  `Papers.arxiv_2303_18158.erratum_lemmaA1_missing_simplex_sum`,
  `Papers.arxiv_2303_18158.convexHull_deltaPartition_lifted`,
  `Papers.arxiv_2303_18158.convexHull_deltaPartition_of_fiberSlice_repr`.

## Formalization Notes

1. `sections/appendix.tex` Lemma A.1 (`\label{lem:conv:Delta:p}`, l. 173): projecting out
   $\lambda \in \mathbb{R}^p$ from $\sum_i \lambda_i \le 1$ and
   $z_i^\top f^-_{il} \le \lambda_i$ drops the cross-block simplex inequalities
   $\sum_i c_i \le 1$ for $c_i \in \{0, w_i\} \cup \{z_i^\top f^-_{il} : l \in \mathcal{L}_i\}$,
   and requires $0 \in \mathcal{Z}$, block-disjoint support, and nonempty nonzero fiber slices
   (`erratum_lemmaA1_missing_simplex_sum`; repaired in
   `convexHull_deltaPartition_of_fiberSlice_repr`).
-/

public section

namespace Papers.arxiv_2303_18158

open scoped Matrix Pointwise

/-! ### Partitioned Lifted Binary Set $\Delta_p$ -/

/-- The partitioned lifted binary set
$\Delta_p(\mathcal{Z}) = \{(w, z) \in \{0, 1\}^\kappa \times \mathcal{Z} :
\forall i \in \kappa,\, w_i \le \sum_{j : d(i)} z_{\langle i, j \rangle}\}$. -/
def deltaPartition {κ : Type*} {d : κ → Type*} [∀ i, Fintype (d i)]
    (Z : Set ((Σ i, d i) → ℝ)) : Set ((κ → ℝ) × ((Σ i, d i) → ℝ)) :=
  {q | (∀ i, q.1 i = 0 ∨ q.1 i = 1) ∧ q.2 ∈ Z ∧ ∀ i : κ, q.1 i ≤ ∑ j : d i, q.2 ⟨i, j⟩}

/-- Definitional equality for `deltaPartition`. -/
lemma deltaPartition_def {κ : Type*} {d : κ → Type*} [∀ i, Fintype (d i)]
    (Z : Set ((Σ i, d i) → ℝ)) :
    deltaPartition Z =
      {q | (∀ i, q.1 i = 0 ∨ q.1 i = 1) ∧ q.2 ∈ Z ∧
        ∀ i : κ, q.1 i ≤ ∑ j : d i, q.2 ⟨i, j⟩} := by
  rfl

/-- Membership characterization for `deltaPartition`. -/
@[simp, grind =]
lemma mem_deltaPartition_iff {κ : Type*} {d : κ → Type*} [∀ i, Fintype (d i)]
    {Z : Set ((Σ i, d i) → ℝ)} {q : (κ → ℝ) × ((Σ i, d i) → ℝ)} :
    q ∈ deltaPartition Z ↔
      (∀ i, q.1 i = 0 ∨ q.1 i = 1) ∧ q.2 ∈ Z ∧ ∀ i : κ, q.1 i ≤ ∑ j : d i, q.2 ⟨i, j⟩ := by
  exact Iff.rfl

/-- The $i$-th single-block fiber slice of $\mathcal{Z} \subseteq \mathbb{R}^{\sum_i d(i)}$,
consisting of blocks $z_i$ obtained when all other blocks $i' \neq i$ vanish. -/
def fiberSlice {κ : Type*} {d : κ → Type*} (Z : Set ((Σ i, d i) → ℝ)) (i : κ) :
    Set (d i → ℝ) :=
  {zi | ∃ z ∈ Z, (∀ j, z ⟨i, j⟩ = zi j) ∧ ∀ i' ≠ i, ∀ j, z ⟨i', j⟩ = 0}

/-- Definitional equality for `fiberSlice`. -/
lemma fiberSlice_def {κ : Type*} {d : κ → Type*} (Z : Set ((Σ i, d i) → ℝ)) (i : κ) :
    fiberSlice Z i =
      {zi | ∃ z ∈ Z, (∀ j, z ⟨i, j⟩ = zi j) ∧ ∀ i' ≠ i, ∀ j, z ⟨i', j⟩ = 0} := by
  rfl

/-- Membership characterization for `fiberSlice`. -/
@[simp, grind =]
lemma mem_fiberSlice_iff {κ : Type*} {d : κ → Type*} {Z : Set ((Σ i, d i) → ℝ)}
    {i : κ} {zi : d i → ℝ} :
    zi ∈ fiberSlice Z i ↔
      ∃ z ∈ Z, (∀ j, z ⟨i, j⟩ = zi j) ∧ ∀ i' ≠ i, ∀ j, z ⟨i', j⟩ = 0 := by
  exact Iff.rfl

/-- Counterexample on two 1-dimensional blocks $\kappa = \mathrm{Fin}\,2$, $d(i) = \mathrm{Fin}\,1$,
and $\mathcal{Z} = \{0, e_{\langle 0, 0 \rangle}, e_{\langle 1, 0 \rangle}\}$ showing that omitting
cross-block sums $\sum_i z_i^\top f^-_{il_i} \le 1$ when eliminating $\lambda \in \mathbb{R}^\kappa$
admits $(0, (1, 1)) \notin \mathrm{conv}(\Delta_p(\mathcal{Z}))$. -/
theorem erratum_lemmaA1_missing_simplex_sum :
    let Z : Set ((Σ _ : Fin 2, Fin 1) → ℝ) :=
      {0, Pi.single ⟨0, 0⟩ 1, Pi.single ⟨1, 0⟩ 1}
    let F0 : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let fPos : Fin 2 → Unit → Fin 1 → ℝ := fun _ _ ↦ 1
    let fNeg : Fin 2 → Unit → Fin 1 → ℝ := fun _ _ ↦ 1
    Z ⊆ {z | ∀ idx, z idx = 0 ∨ z idx = 1} ∧
      (0 : (Σ _ : Fin 2, Fin 1) → ℝ) ∈ Z ∧
      (∀ z ∈ Z, ∀ i₁ i₂ : Fin 2, i₁ ≠ i₂ → (∃ j₁, z ⟨i₁, j₁⟩ ≠ 0) → ∀ j₂, z ⟨i₂, j₂⟩ = 0) ∧
      (∀ i : Fin 2, (fiberSlice Z i \ {0}).Nonempty ∧
        convexHull ℝ (fiberSlice Z i \ {0}) =
          {zi : Fin 1 → ℝ | 0 ≤ F0 i *ᵥ zi ∧ (∀ k : Unit, 1 ≤ zi ⬝ᵥ fPos i k) ∧
            ∀ l : Unit, zi ⬝ᵥ fNeg i l ≤ 1}) ∧
      (let q : (Fin 2 → ℝ) × ((Σ _ : Fin 2, Fin 1) → ℝ) := (0, 1)
       (∀ i, 0 ≤ q.1 i ∧ q.1 i ≤ 1) ∧ ∑ i, q.1 i ≤ 1 ∧
         (∀ i, 0 ≤ F0 i *ᵥ (fun j ↦ q.2 ⟨i, j⟩) ∧
           (∀ k : Unit, q.1 i ≤ (fun j ↦ q.2 ⟨i, j⟩) ⬝ᵥ fPos i k) ∧
           (∀ l : Unit, (fun j ↦ q.2 ⟨i, j⟩) ⬝ᵥ fNeg i l ≤ 1) ∧
           ∀ k l : Unit, (fun j ↦ q.2 ⟨i, j⟩) ⬝ᵥ fNeg i l ≤
             (fun j ↦ q.2 ⟨i, j⟩) ⬝ᵥ fPos i k) ∧
         q ∉ convexHull ℝ (deltaPartition Z)) := by
  intro Z F0 fPos fNeg
  refine ⟨?_, .inl rfl, ?_, fun i ↦ ?_, ?_⟩
  · rintro z (rfl | rfl | rfl) idx
    · exact .inl rfl
    · by_cases h : idx = ⟨0, 0⟩ <;> simp [h]
    · by_cases h : idx = ⟨1, 0⟩ <;> simp [h]
  · rintro z (rfl | rfl | rfl) i₁ i₂ hne ⟨j₁, hj₁⟩ j₂
    · exact False.elim (hj₁ rfl)
    · fin_cases j₁; fin_cases j₂
      fin_cases i₁ <;> fin_cases i₂ <;> simp at hne hj₁ ⊢
    · fin_cases j₁; fin_cases j₂
      fin_cases i₁ <;> fin_cases i₂ <;> simp at hne hj₁ ⊢
  · have hslice : fiberSlice Z i \ {0} = {(1 : Fin 1 → ℝ)} := by
      ext zi
      simp only [Set.mem_sdiff, mem_fiberSlice_iff, Set.mem_singleton_iff]
      refine ⟨?_, fun h ↦ ?_⟩
      · rintro ⟨⟨z, hz, hzi, _⟩, hne0⟩
        rcases hz with rfl | rfl | rfl
        · exact False.elim (hne0 (funext fun j ↦ by fin_cases j; exact (hzi 0).symm))
        · fin_cases i
          · ext j; fin_cases j; simpa using (hzi 0).symm
          · exact False.elim (hne0 (funext fun j ↦ by fin_cases j; simpa using (hzi 0).symm))
        · fin_cases i
          · exact False.elim (hne0 (funext fun j ↦ by fin_cases j; simpa using (hzi 0).symm))
          · ext j; fin_cases j; simpa using (hzi 0).symm
      · subst h
        refine ⟨⟨Pi.single ⟨i, 0⟩ 1, ?_, by simp, fun i' hi' ↦ ?_⟩, by simp⟩
        · fin_cases i <;> simp [Z]
        · simp [hi'.symm]
    refine ⟨⟨1, by rw [hslice]; rfl⟩, ?_⟩
    rw [hslice, convexHull_singleton]
    ext zi
    simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq, F0, fPos, fNeg, Matrix.one_mulVec,
      Pi.le_def, Unique.forall_iff, Pi.zero_apply, dotProduct, Fintype.sum_unique, Pi.one_apply,
      mul_one]
    exact ⟨fun h ↦ by subst h; norm_num, fun ⟨_, h1, h2⟩ ↦ funext fun j ↦ by
      fin_cases j; exact le_antisymm h2 h1⟩
  · refine ⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩, by simp, fun _ ↦ ⟨fun _ ↦ ?_, fun _ ↦ ?_,
      fun _ ↦ ?_, fun _ _ ↦ by simp [fPos, fNeg]⟩, fun hmem ↦ ?_⟩
    · simp [F0]
    · simp [fPos, dotProduct]
    · simp [fNeg, dotProduct]
    · have hsum_le : convexHull ℝ (deltaPartition Z) ⊆
          {r : (Fin 2 → ℝ) × ((Σ _ : Fin 2, Fin 1) → ℝ) | r.2 ⟨0, 0⟩ + r.2 ⟨1, 0⟩ ≤ 1} := by
        refine convexHull_min (fun r hr ↦ ?_) ?_
        · change r.2 ⟨0, 0⟩ + r.2 ⟨1, 0⟩ ≤ 1
          rcases hr.2.1 with h | h | h
          · rw [h]; norm_num
          · rw [h]; simp
          · rw [h]; simp
        · rintro r₁ hr₁ r₂ hr₂ a b ha hb hab
          change a * r₁.2 ⟨0, 0⟩ + b * r₂.2 ⟨0, 0⟩ + (a * r₁.2 ⟨1, 0⟩ + b * r₂.2 ⟨1, 0⟩) ≤ 1
          dsimp at hr₁ hr₂
          nlinarith
      have hbad : (1 : ℝ) + 1 ≤ 1 := hsum_le hmem
      norm_num at hbad

private def blockEmbed {κ : Type*} [DecidableEq κ] (d : κ → Type*) (i : κ) :
    (d i → ℝ) →ₗ[ℝ] ((Σ i', d i') → ℝ) where
  toFun := fun u idx ↦ if h : idx.1 = i then u (h ▸ idx.2) else 0
  map_add' := fun u₁ u₂ ↦ by ext ⟨i', j⟩; by_cases h : i' = i <;> simp [h]
  map_smul' := fun c u ↦ by ext ⟨i', j⟩; by_cases h : i' = i <;> simp [h]

private lemma convexHull_deltaPartition_subset_lifted
    {κ : Type*} {d : κ → Type*} {M_idx K_idx L_idx : κ → Type*}
    [Fintype κ] [∀ i, Fintype (d i)]
    {Z : Set ((Σ i, d i) → ℝ)}
    (hdisj : ∀ z ∈ Z, ∀ i₁ i₂, i₁ ≠ i₂ → (∃ j₁, z ⟨i₁, j₁⟩ ≠ 0) → ∀ j₂, z ⟨i₂, j₂⟩ = 0)
    {F0 : ∀ i, Matrix (M_idx i) (d i) ℝ}
    {fPos : ∀ i, K_idx i → d i → ℝ} {fNeg : ∀ i, L_idx i → d i → ℝ}
    (hrepr : ∀ i, convexHull ℝ (fiberSlice Z i \ {0}) =
      {zi | 0 ≤ F0 i *ᵥ zi ∧ (∀ k, 1 ≤ zi ⬝ᵥ fPos i k) ∧ ∀ l, zi ⬝ᵥ fNeg i l ≤ 1}) :
    convexHull ℝ (deltaPartition Z) ⊆
      {q : (κ → ℝ) × ((Σ i, d i) → ℝ) | ∃ lam : κ → ℝ,
        (∀ i, 0 ≤ lam i ∧ lam i ≤ 1) ∧ ∑ i, lam i ≤ 1 ∧
        (∀ i, 0 ≤ q.1 i ∧ q.1 i ≤ lam i) ∧
        ∀ i, 0 ≤ F0 i *ᵥ (fun j ↦ q.2 ⟨i, j⟩) ∧
          (∀ k, lam i ≤ (fun j ↦ q.2 ⟨i, j⟩) ⬝ᵥ fPos i k) ∧
          ∀ l, (fun j ↦ q.2 ⟨i, j⟩) ⬝ᵥ fNeg i l ≤ lam i} := by
  classical
  refine convexHull_min (fun q ⟨hq1, hq2, hqsum⟩ ↦ ?_) ?_
  · by_cases hzero : q.2 = 0
    · refine ⟨0, fun _ ↦ ⟨le_rfl, zero_le_one⟩, by simp, fun i ↦ ?_, fun i ↦ ?_⟩
      · have hle0 : q.1 i ≤ 0 := by simpa [hzero] using hqsum i
        rcases hq1 i with h | h <;> [exact ⟨by simp [h], by simp [h]⟩; linarith]
      · have hzi0 : (fun j : d i ↦ q.2 ⟨i, j⟩) = 0 := by ext j; simp [hzero]
        refine ⟨fun m ↦ ?_, fun k ↦ ?_, fun l ↦ ?_⟩ <;> simp [hzi0]
    · have hex : ∃ i₀ j₀, q.2 ⟨i₀, j₀⟩ ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hzero (funext fun ⟨i, j⟩ ↦ hall i j)
      obtain ⟨i₀, j₀, hj₀⟩ := hex
      have hother (i' : κ) (hi' : i' ≠ i₀) (j : d i') : q.2 ⟨i', j⟩ = 0 :=
        hdisj q.2 hq2 i₀ i' hi'.symm ⟨j₀, hj₀⟩ j
      have hslice_mem : (fun j ↦ q.2 ⟨i₀, j⟩) ∈ convexHull ℝ (fiberSlice Z i₀ \ {0}) := by
        refine subset_convexHull ℝ _ ⟨⟨q.2, hq2, fun _ ↦ rfl, hother⟩, ?_⟩
        intro h0'
        exact hj₀ (congrFun h0' j₀)
      rw [hrepr i₀] at hslice_mem
      refine ⟨Pi.single i₀ 1, fun i ↦ ?_, by simp, fun i ↦ ?_, fun i ↦ ?_⟩
      · by_cases hi : i = i₀ <;> simp [hi, zero_le_one]
      · by_cases hi : i = i₀
        · subst hi
          rcases hq1 i with h | h <;> simp [h]
        · have hle0 : q.1 i ≤ 0 := by simpa [hother i hi] using hqsum i
          rcases hq1 i with h | h <;> [simp [hi, h]; linarith]
      · by_cases hi : i = i₀
        · subst hi
          simpa using hslice_mem
        · have hzi0 : (fun j : d i ↦ q.2 ⟨i, j⟩) = 0 := by ext j; simp [hother i hi]
          refine ⟨fun m ↦ ?_, fun k ↦ ?_, fun l ↦ ?_⟩ <;> simp [hi, hzi0]
  · rintro q₁ ⟨lam₁, hlam₁01, hsum₁, hq₁lam, hfib₁⟩
      q₂ ⟨lam₂, hlam₂01, hsum₂, hq₂lam, hfib₂⟩ a b ha hb hab
    refine ⟨a • lam₁ + b • lam₂, fun i ↦ ⟨?_, ?_⟩, ?_, fun i ↦ ⟨?_, ?_⟩,
      fun i ↦ ⟨?_, fun k ↦ ?_, fun l ↦ ?_⟩⟩
    · exact add_nonneg (mul_nonneg ha (hlam₁01 i).1) (mul_nonneg hb (hlam₂01 i).1)
    · dsimp; nlinarith [(hlam₁01 i).2, (hlam₂01 i).2]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      nlinarith
    · exact add_nonneg (mul_nonneg ha (hq₁lam i).1) (mul_nonneg hb (hq₂lam i).1)
    · dsimp; nlinarith [(hq₁lam i).2, (hq₂lam i).2]
    · intro m
      have hadd : (fun j ↦ (a • q₁ + b • q₂).2 ⟨i, j⟩) =
          a • (fun j ↦ q₁.2 ⟨i, j⟩) + b • (fun j ↦ q₂.2 ⟨i, j⟩) := rfl
      rw [hadd, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
      exact add_nonneg (mul_nonneg ha ((hfib₁ i).1 m)) (mul_nonneg hb ((hfib₂ i).1 m))
    · have hadd : (fun j ↦ (a • q₁ + b • q₂).2 ⟨i, j⟩) =
          a • (fun j ↦ q₁.2 ⟨i, j⟩) + b • (fun j ↦ q₂.2 ⟨i, j⟩) := rfl
      rw [hadd, add_dotProduct, smul_dotProduct, smul_dotProduct]
      dsimp [smul_eq_mul]
      nlinarith [(hfib₁ i).2.1 k, (hfib₂ i).2.1 k]
    · have hadd : (fun j ↦ (a • q₁ + b • q₂).2 ⟨i, j⟩) =
          a • (fun j ↦ q₁.2 ⟨i, j⟩) + b • (fun j ↦ q₂.2 ⟨i, j⟩) := rfl
      rw [hadd, add_dotProduct, smul_dotProduct, smul_dotProduct]
      dsimp [smul_eq_mul]
      nlinarith [(hfib₁ i).2.2 l, (hfib₂ i).2.2 l]

private lemma mem_convexHull_deltaPartition_blockLift
    {κ : Type*} {d : κ → Type*} [DecidableEq κ] [∀ i, Fintype (d i)]
    {Z : Set ((Σ i, d i) → ℝ)} (hZ : Z ⊆ {z | ∀ idx, z idx = 0 ∨ z idx = 1})
    (i : κ) (b : ℝ) (hb : b = 0 ∨ b = 1) {u : d i → ℝ}
    (hu : u ∈ convexHull ℝ (fiberSlice Z i \ {0})) :
    (Pi.single i b, blockEmbed d i u) ∈ convexHull ℝ (deltaPartition Z) := by
  have hslice_bin : fiberSlice Z i ⊆ {zi | ∀ j, zi j = 0 ∨ zi j = 1} := by
    rintro zi ⟨z, hz, hzi, -⟩ j
    simpa [hzi j] using hZ hz ⟨i, j⟩
  let L : (d i → ℝ) →ᵃ[ℝ] ((κ → ℝ) × ((Σ i', d i') → ℝ)) :=
    { toFun := fun v ↦ (Pi.single i b, blockEmbed d i v)
      linear := LinearMap.prod 0 (blockEmbed d i)
      map_vadd' := fun v₁ v₂ ↦ by simp [vadd_eq_add] }
  have hsub : L '' (fiberSlice Z i \ {0}) ⊆ deltaPartition Z := by
    rintro _ ⟨v, ⟨⟨z, hz, hzv, hother⟩, hvne⟩, rfl⟩
    have hz_eq : blockEmbed d i v = z := by
      ext ⟨i', j⟩
      by_cases h : i' = i
      · subst h; simp [blockEmbed, hzv j]
      · simp [blockEmbed, h, hother i' h j]
    refine ⟨fun i' ↦ ?_, ?_, fun i' ↦ ?_⟩
    · change (Pi.single i b : κ → ℝ) i' = 0 ∨ (Pi.single i b : κ → ℝ) i' = 1
      by_cases h : i' = i
      · subst h; simpa using hb
      · simp [h]
    · change blockEmbed d i v ∈ Z
      rwa [hz_eq]
    · change (Pi.single i b : κ → ℝ) i' ≤ ∑ j : d i', (blockEmbed d i v) ⟨i', j⟩
      rw [hz_eq]
      by_cases h : i' = i
      · subst h
        rw [Pi.single_eq_same]
        have hex : ∃ j₀ : d i', v j₀ = 1 := by
          by_contra hall; push Not at hall
          exact hvne (funext fun j ↦
            ((hslice_bin ⟨z, hz, hzv, hother⟩ j).resolve_right (hall j)))
        obtain ⟨j₀, hj₀⟩ := hex
        have h1 : 1 ≤ ∑ j : d i', z ⟨i', j⟩ := by
          have hz_j0 : z ⟨i', j₀⟩ = 1 := (hzv j₀).trans hj₀
          rw [← hz_j0]
          exact Finset.single_le_sum (f := fun j ↦ z ⟨i', j⟩)
            (fun j _ ↦ by rcases hZ hz ⟨i', j⟩ with h0' | h1' <;> linarith)
            (Finset.mem_univ j₀)
        rcases hb with rfl | rfl <;> linarith
      · rw [Pi.single_eq_of_ne h]
        simp [hother i' h]
  refine convexHull_mono hsub ?_
  rw [← L.image_convexHull]
  exact ⟨u, hu, rfl⟩

private lemma lifted_subset_convexHull_deltaPartition
    {κ : Type*} {d : κ → Type*} {M_idx K_idx L_idx : κ → Type*}
    [Fintype κ] [∀ i, Fintype (d i)]
    {Z : Set ((Σ i, d i) → ℝ)} (hZ : Z ⊆ {z | ∀ idx, z idx = 0 ∨ z idx = 1})
    (h0 : (0 : (Σ i, d i) → ℝ) ∈ Z)
    (hne : ∀ i, (fiberSlice Z i \ {0}).Nonempty)
    {F0 : ∀ i, Matrix (M_idx i) (d i) ℝ}
    {fPos : ∀ i, K_idx i → d i → ℝ} {fNeg : ∀ i, L_idx i → d i → ℝ}
    (hrepr : ∀ i, convexHull ℝ (fiberSlice Z i \ {0}) =
      {zi | 0 ≤ F0 i *ᵥ zi ∧ (∀ k, 1 ≤ zi ⬝ᵥ fPos i k) ∧ ∀ l, zi ⬝ᵥ fNeg i l ≤ 1}) :
    {q : (κ → ℝ) × ((Σ i, d i) → ℝ) | ∃ lam : κ → ℝ,
      (∀ i, 0 ≤ lam i ∧ lam i ≤ 1) ∧ ∑ i, lam i ≤ 1 ∧
      (∀ i, 0 ≤ q.1 i ∧ q.1 i ≤ lam i) ∧
      ∀ i, 0 ≤ F0 i *ᵥ (fun j ↦ q.2 ⟨i, j⟩) ∧
        (∀ k, lam i ≤ (fun j ↦ q.2 ⟨i, j⟩) ⬝ᵥ fPos i k) ∧
        ∀ l, (fun j ↦ q.2 ⟨i, j⟩) ⬝ᵥ fNeg i l ≤ lam i} ⊆
      convexHull ℝ (deltaPartition Z) := by
  classical
  rintro q ⟨lam, hlam01, hsum, hqlam, hfib⟩
  have h0_mem : ((0 : κ → ℝ), (0 : (Σ i, d i) → ℝ)) ∈ convexHull ℝ (deltaPartition Z) :=
    subset_convexHull ℝ _ ⟨fun _ ↦ .inl rfl, h0, by simp⟩
  let μ : Option κ → ℝ := fun o ↦
    match o with
    | none => 1 - ∑ i, lam i
    | some i => lam i
  let pt : Option κ → (κ → ℝ) × ((Σ i, d i) → ℝ) := fun o ↦
    match o with
    | none => (0, 0)
    | some i =>
      if _ : 0 < lam i then
        (Pi.single i (q.1 i / lam i), blockEmbed d i ((lam i)⁻¹ • fun j ↦ q.2 ⟨i, j⟩))
      else (0, 0)
  have hpt_mem (o : Option κ) : pt o ∈ convexHull ℝ (deltaPartition Z) := by
    cases o with
    | none => exact h0_mem
    | some i =>
      dsimp only [pt]
      split_ifs with hpos
      · let u : d i → ℝ := (lam i)⁻¹ • fun j ↦ q.2 ⟨i, j⟩
        have hu : u ∈ convexHull ℝ (fiberSlice Z i \ {0}) := by
          rw [hrepr i]
          refine ⟨?_, fun k ↦ ?_, fun l ↦ ?_⟩
          · rw [Matrix.mulVec_smul]
            exact fun m ↦ mul_nonneg (inv_nonneg.mpr (hlam01 i).1) ((hfib i).1 m)
          · rw [smul_dotProduct, smul_eq_mul]
            exact (le_inv_mul_iff₀ hpos).mpr (by simpa [mul_comm] using (hfib i).2.1 k)
          · rw [smul_dotProduct, smul_eq_mul]
            exact (inv_mul_le_iff₀ hpos).mpr (by simpa [mul_comm] using (hfib i).2.2 l)
        let t : ℝ := q.1 i / lam i
        have ht0 : 0 ≤ t := div_nonneg (hqlam i).1 hpos.le
        have ht1 : t ≤ 1 := (div_le_one hpos).mpr (hqlam i).2
        have h0u := mem_convexHull_deltaPartition_blockLift hZ i 0 (.inl rfl) hu
        have h1u := mem_convexHull_deltaPartition_blockLift hZ i 1 (.inr rfl) hu
        have hcomb : ((Pi.single i t : κ → ℝ), blockEmbed d i u) =
            (1 - t) • ((Pi.single i (0 : ℝ) : κ → ℝ), blockEmbed d i u) +
            t • ((Pi.single i (1 : ℝ) : κ → ℝ), blockEmbed d i u) := by
          ext i'
          · by_cases hi' : i' = i <;> simp [hi']
          · simp only [Prod.smul_mk, Prod.mk_add_mk]
            have hlin : (1 - t) • blockEmbed d i u + t • blockEmbed d i u = blockEmbed d i u := by
              rw [← add_smul]; simp
            exact congrFun hlin.symm i'
        rw [hcomb]
        exact (convex_convexHull ℝ _) h0u h1u (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
      · exact h0_mem
  have hsum_μ : ∑ o : Option κ, μ o = 1 := by simp [Fintype.sum_option, μ]
  have hμ_nonneg (o : Option κ) : 0 ≤ μ o := by
    cases o with
    | none => exact sub_nonneg.mpr hsum
    | some i => exact (hlam01 i).1
  have hsum_pt : ∑ o : Option κ, μ o • pt o = q := by
    rw [Fintype.sum_option]
    have hnone : μ none • pt none = 0 := by simp [pt]
    rw [hnone, zero_add]
    have hterm (i : κ) : lam i • pt (some i) =
        ((Pi.single i (q.1 i) : κ → ℝ), blockEmbed d i (fun j ↦ q.2 ⟨i, j⟩)) := by
      dsimp only [pt]
      split_ifs with hpos
      · ext i'
        · by_cases hi' : i' = i
          · subst hi'
            simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same]
            field_simp
          · simp [hi']
        · simp only [Prod.smul_snd, ← LinearMap.map_smul, smul_smul,
            mul_inv_cancel₀ hpos.ne', one_smul]
      · have hslice_bin : fiberSlice Z i ⊆ {zi | ∀ j, zi j = 0 ∨ zi j = 1} := by
          rintro zi ⟨z, hz, hzi, -⟩ j
          simpa [hzi j] using hZ hz ⟨i, j⟩
        have hlam_zero : lam i = 0 := le_antisymm (le_of_not_gt hpos) (hlam01 i).1
        have hq1_zero : q.1 i = 0 := le_antisymm ((hqlam i).2.trans_eq hlam_zero) (hqlam i).1
        have hq2_zero : (fun j ↦ q.2 ⟨i, j⟩) = 0 :=
          eq_zero_of_homog_sdiff_zero_repr hslice_bin (hne i) (hrepr i) (hfib i).1
            (fun k ↦ hlam_zero ▸ (hfib i).2.1 k) (fun l ↦ hlam_zero ▸ (hfib i).2.2 l)
        ext i'
        · simp [hlam_zero, hq1_zero]
        · simp [hlam_zero, hq2_zero]
    simp_rw [μ, hterm]
    ext i'
    · simp [Prod.fst_sum]
    · rcases i' with ⟨i₀, j₀⟩
      simp only [Prod.snd_sum, Finset.sum_apply, blockEmbed, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro i _ hne'; simp [hne'.symm]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ i₀))
  rw [← hsum_pt]
  exact (convex_convexHull ℝ _).sum_mem (fun o _ ↦ hμ_nonneg o) hsum_μ (fun o _ ↦ hpt_mem o)

/-- Lifted representation of $\mathrm{conv}(\Delta_p(\mathcal{Z}))$ via block multipliers
$\lambda \in [0, 1]^\kappa$ with $\sum_i \lambda_i \le 1$ when $\mathcal{Z} \subseteq \{0, 1\}^D$
contains $0$, has pairwise block-disjoint supports, and has nonempty nonzero fiber slices. -/
theorem convexHull_deltaPartition_lifted
    {κ : Type*} {d : κ → Type*} {M_idx K_idx L_idx : κ → Type*}
    [Fintype κ] [∀ i, Fintype (d i)]
    {Z : Set ((Σ i, d i) → ℝ)} (hZ : Z ⊆ {z | ∀ idx, z idx = 0 ∨ z idx = 1})
    (h0 : (0 : (Σ i, d i) → ℝ) ∈ Z)
    (hdisj : ∀ z ∈ Z, ∀ i₁ i₂, i₁ ≠ i₂ → (∃ j₁, z ⟨i₁, j₁⟩ ≠ 0) → ∀ j₂, z ⟨i₂, j₂⟩ = 0)
    (hne : ∀ i, (fiberSlice Z i \ {0}).Nonempty)
    {F0 : ∀ i, Matrix (M_idx i) (d i) ℝ}
    {fPos : ∀ i, K_idx i → d i → ℝ} {fNeg : ∀ i, L_idx i → d i → ℝ}
    (hrepr : ∀ i, convexHull ℝ (fiberSlice Z i \ {0}) =
      {zi | 0 ≤ F0 i *ᵥ zi ∧ (∀ k, 1 ≤ zi ⬝ᵥ fPos i k) ∧ ∀ l, zi ⬝ᵥ fNeg i l ≤ 1}) :
    convexHull ℝ (deltaPartition Z) =
      {q : (κ → ℝ) × ((Σ i, d i) → ℝ) | ∃ lam : κ → ℝ,
        (∀ i, 0 ≤ lam i ∧ lam i ≤ 1) ∧ ∑ i, lam i ≤ 1 ∧
        (∀ i, 0 ≤ q.1 i ∧ q.1 i ≤ lam i) ∧
        ∀ i, 0 ≤ F0 i *ᵥ (fun j ↦ q.2 ⟨i, j⟩) ∧
          (∀ k, lam i ≤ (fun j ↦ q.2 ⟨i, j⟩) ⬝ᵥ fPos i k) ∧
          ∀ l, (fun j ↦ q.2 ⟨i, j⟩) ⬝ᵥ fNeg i l ≤ lam i} :=
  Set.Subset.antisymm
    (convexHull_deltaPartition_subset_lifted hdisj hrepr)
    (lifted_subset_convexHull_deltaPartition hZ h0 hne hrepr)

/-- Exact Fourier–Motzkin projected characterization of $\mathrm{conv}(\Delta_p(\mathcal{Z}))$
from finite block slice descriptions of $\mathrm{conv}(\mathrm{fiberSlice}\;\mathcal{Z}\;i
\setminus \{0\})$, including the cross-block simplex inequalities $\sum_i c_i \le 1$ for
$c_i \in \{0, w_i\} \cup \{z_i^\top f^-_{il}\}$. -/
theorem convexHull_deltaPartition_of_fiberSlice_repr
    {κ : Type*} {d : κ → Type*} {M_idx K_idx L_idx : κ → Type*}
    [Fintype κ] [∀ i, Fintype (d i)] [∀ i, Finite (L_idx i)]
    {Z : Set ((Σ i, d i) → ℝ)} (hZ : Z ⊆ {z | ∀ idx, z idx = 0 ∨ z idx = 1})
    (h0 : (0 : (Σ i, d i) → ℝ) ∈ Z)
    (hdisj : ∀ z ∈ Z, ∀ i₁ i₂, i₁ ≠ i₂ → (∃ j₁, z ⟨i₁, j₁⟩ ≠ 0) → ∀ j₂, z ⟨i₂, j₂⟩ = 0)
    (hne : ∀ i, (fiberSlice Z i \ {0}).Nonempty)
    {F0 : ∀ i, Matrix (M_idx i) (d i) ℝ}
    {fPos : ∀ i, K_idx i → d i → ℝ} {fNeg : ∀ i, L_idx i → d i → ℝ}
    (hrepr : ∀ i, convexHull ℝ (fiberSlice Z i \ {0}) =
      {zi | 0 ≤ F0 i *ᵥ zi ∧ (∀ k, 1 ≤ zi ⬝ᵥ fPos i k) ∧ ∀ l, zi ⬝ᵥ fNeg i l ≤ 1}) :
    convexHull ℝ (deltaPartition Z) =
      {q : (κ → ℝ) × ((Σ i, d i) → ℝ) |
        (∀ i, 0 ≤ q.1 i ∧ q.1 i ≤ 1) ∧
        (∀ i, 0 ≤ F0 i *ᵥ (fun j ↦ q.2 ⟨i, j⟩) ∧
          (∀ k, q.1 i ≤ (fun j ↦ q.2 ⟨i, j⟩) ⬝ᵥ fPos i k) ∧
          (∀ l, (fun j ↦ q.2 ⟨i, j⟩) ⬝ᵥ fNeg i l ≤ 1) ∧
          ∀ k l, (fun j ↦ q.2 ⟨i, j⟩) ⬝ᵥ fNeg i l ≤ (fun j ↦ q.2 ⟨i, j⟩) ⬝ᵥ fPos i k) ∧
        ∀ c : κ → ℝ,
          (∀ i, c i = 0 ∨ c i = q.1 i ∨
            ∃ l : L_idx i, c i = (fun j ↦ q.2 ⟨i, j⟩) ⬝ᵥ fNeg i l) →
          ∑ i, c i ≤ 1} := by
  rw [convexHull_deltaPartition_lifted hZ h0 hdisj hne hrepr]
  ext q
  simp only [Set.mem_ofPred_eq]
  refine ⟨?_, fun ⟨hq01, hfib, hcsum⟩ ↦ ?_⟩
  · rintro ⟨lam, hlam01, hsum, hqlam, hfib⟩
    refine ⟨fun i ↦ ⟨(hqlam i).1, (hqlam i).2.trans (hlam01 i).2⟩,
      fun i ↦ ⟨(hfib i).1, fun k ↦ (hqlam i).2.trans ((hfib i).2.1 k),
        fun l ↦ ((hfib i).2.2 l).trans (hlam01 i).2,
        fun k l ↦ ((hfib i).2.2 l).trans ((hfib i).2.1 k)⟩,
      fun c hc ↦ (Finset.sum_le_sum fun i _ ↦ ?_).trans hsum⟩
    rcases hc i with h | h | ⟨l, h⟩
    · rw [h]; exact (hlam01 i).1
    · rw [h]; exact (hqlam i).2
    · rw [h]; exact (hfib i).2.2 l
  · classical
    let fL (i : κ) : Fintype (L_idx i) := Fintype.ofFinite (L_idx i)
    let S (i : κ) : Finset ℝ :=
      insert 0 (insert (q.1 i) (@Finset.univ (L_idx i) (fL i) |>.image
        fun l ↦ (fun j ↦ q.2 ⟨i, j⟩) ⬝ᵥ fNeg i l))
    have hS (i : κ) : (S i).Nonempty := Finset.insert_nonempty _ _
    let lam : κ → ℝ := fun i ↦ (S i).max' (hS i)
    have h0_le (i : κ) : 0 ≤ lam i :=
      Finset.le_max' (S i) 0 (Finset.mem_insert_self _ _)
    have hq_le (i : κ) : q.1 i ≤ lam i :=
      Finset.le_max' (S i) (q.1 i) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have hfNeg_le (i : κ) (l : L_idx i) : (fun j ↦ q.2 ⟨i, j⟩) ⬝ᵥ fNeg i l ≤ lam i :=
      Finset.le_max' (S i) _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (@Finset.mem_univ _ (fL i) l))))
    have hlam_sum : ∑ i, lam i ≤ 1 := by
      refine hcsum lam fun i ↦ ?_
      have hmem := (S i).max'_mem (hS i)
      rcases Finset.mem_insert.mp hmem with h | h
      · exact .inl h
      · rcases Finset.mem_insert.mp h with h' | h'
        · exact .inr (.inl h')
        · obtain ⟨l, -, hl⟩ := Finset.mem_image.mp h'
          exact .inr (.inr ⟨l, hl.symm⟩)
    refine ⟨lam, fun i ↦ ⟨h0_le i, Finset.max'_le (S i) (hS i) 1 ?_⟩, hlam_sum,
      fun i ↦ ⟨(hq01 i).1, hq_le i⟩,
      fun i ↦ ⟨(hfib i).1, fun k ↦ Finset.max'_le (S i) (hS i) _ ?_, hfNeg_le i⟩⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact zero_le_one
      · rcases Finset.mem_insert.mp hx' with rfl | hx''
        · exact (hq01 i).2
        · obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hx''
          exact (hfib i).2.2.1 l
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact (hq01 i).1.trans ((hfib i).2.1 k)
      · rcases Finset.mem_insert.mp hx' with rfl | hx''
        · exact (hfib i).2.1 k
        · obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hx''
          exact (hfib i).2.2.2 k l

/-- Unconditional non-degenerate two-block instantiation witness for
`convexHull_deltaPartition_of_fiberSlice_repr` on $\kappa = \mathrm{Fin}\,2$ with
$d(i) = \mathrm{Fin}\,2$, showing all standing hypotheses hold jointly, the projected convex hull
identity applies, and the fractional point $((1/2, 1/2), 1/2 \cdot \mathbf{1})$ lies in
$\mathrm{conv}(\Delta_p(\mathcal{Z}))$. -/
theorem exists_deltaPartition_repr_witness :
    let Z : Set ((Σ _ : Fin 2, Fin 2) → ℝ) :=
      {0, fun idx ↦ if idx.1 = 0 then 1 else 0, fun idx ↦ if idx.1 = 1 then 1 else 0}
    let F0 : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let fPos : Fin 2 → Fin 2 → Fin 2 → ℝ := fun _ k ↦ Pi.single k 1
    let fNeg : Fin 2 → Fin 2 → Fin 2 → ℝ := fun _ l ↦ Pi.single l 1
    Z ⊆ {z | ∀ idx, z idx = 0 ∨ z idx = 1} ∧
      (0 : (Σ _ : Fin 2, Fin 2) → ℝ) ∈ Z ∧
      (∀ z ∈ Z, ∀ i₁ i₂ : Fin 2, i₁ ≠ i₂ → (∃ j₁, z ⟨i₁, j₁⟩ ≠ 0) → ∀ j₂, z ⟨i₂, j₂⟩ = 0) ∧
      (∀ i : Fin 2, (fiberSlice Z i \ {0}).Nonempty) ∧
      (∀ i : Fin 2, convexHull ℝ (fiberSlice Z i \ {0}) =
        {zi | 0 ≤ F0 i *ᵥ zi ∧ (∀ k, 1 ≤ zi ⬝ᵥ fPos i k) ∧ ∀ l, zi ⬝ᵥ fNeg i l ≤ 1}) ∧
      convexHull ℝ (deltaPartition Z) =
        {q : (Fin 2 → ℝ) × ((Σ _ : Fin 2, Fin 2) → ℝ) |
          (∀ i, 0 ≤ q.1 i ∧ q.1 i ≤ 1) ∧
          (∀ i, 0 ≤ F0 i *ᵥ (fun j ↦ q.2 ⟨i, j⟩) ∧
            (∀ k, q.1 i ≤ (fun j ↦ q.2 ⟨i, j⟩) ⬝ᵥ fPos i k) ∧
            (∀ l, (fun j ↦ q.2 ⟨i, j⟩) ⬝ᵥ fNeg i l ≤ 1) ∧
            ∀ k l, (fun j ↦ q.2 ⟨i, j⟩) ⬝ᵥ fNeg i l ≤ (fun j ↦ q.2 ⟨i, j⟩) ⬝ᵥ fPos i k) ∧
          ∀ c : Fin 2 → ℝ,
            (∀ i, c i = 0 ∨ c i = q.1 i ∨
              ∃ l : Fin 2, c i = (fun j ↦ q.2 ⟨i, j⟩) ⬝ᵥ fNeg i l) →
            ∑ i, c i ≤ 1} ∧
      ((fun _ : Fin 2 ↦ (1 / 2 : ℝ)), (fun _ : Σ _ : Fin 2, Fin 2 ↦ (1 / 2 : ℝ))) ∈
        convexHull ℝ (deltaPartition Z) := by
  intro Z F0 fPos fNeg
  have hZ : Z ⊆ {z | ∀ idx, z idx = 0 ∨ z idx = 1} := by
    rintro z (rfl | rfl | rfl) ⟨i, j⟩
    · exact .inl rfl
    · fin_cases i <;> simp
    · fin_cases i <;> simp
  have h0 : (0 : (Σ _ : Fin 2, Fin 2) → ℝ) ∈ Z := .inl rfl
  have hdisj : ∀ z ∈ Z, ∀ i₁ i₂ : Fin 2, i₁ ≠ i₂ →
      (∃ j₁, z ⟨i₁, j₁⟩ ≠ 0) → ∀ j₂, z ⟨i₂, j₂⟩ = 0 := by
    rintro z (rfl | rfl | rfl) i₁ i₂ hne ⟨j₁, hj₁⟩ j₂
    · exact False.elim (hj₁ rfl)
    · fin_cases i₁ <;> fin_cases i₂ <;> simp at hne hj₁ ⊢
    · fin_cases i₁ <;> fin_cases i₂ <;> simp at hne hj₁ ⊢
  have hslice (i : Fin 2) : fiberSlice Z i \ {0} = {(1 : Fin 2 → ℝ)} := by
    ext zi
    simp only [Set.mem_sdiff, mem_fiberSlice_iff, Set.mem_singleton_iff]
    refine ⟨?_, fun h ↦ ?_⟩
    · rintro ⟨⟨z, hz, hzi, _⟩, hne0⟩
      rcases hz with rfl | rfl | rfl
      · exact False.elim (hne0 (funext fun j ↦ (hzi j).symm))
      · fin_cases i
        · ext j; simpa using (hzi j).symm
        · exact False.elim (hne0 (funext fun j ↦ by simpa using (hzi j).symm))
      · fin_cases i
        · exact False.elim (hne0 (funext fun j ↦ by simpa using (hzi j).symm))
        · ext j; simpa using (hzi j).symm
    · subst h
      fin_cases i
      · refine ⟨⟨fun idx ↦ if idx.1 = 0 then 1 else 0, .inr (.inl rfl),
          fun _ ↦ by simp, fun i' hi' _ ↦ by fin_cases i' <;> simp at hi' ⊢⟩, ?_⟩
        intro h0'; exact one_ne_zero (congrFun h0' 0)
      · refine ⟨⟨fun idx ↦ if idx.1 = 1 then 1 else 0, .inr (.inr rfl),
          fun _ ↦ by simp, fun i' hi' _ ↦ by fin_cases i' <;> simp at hi' ⊢⟩, ?_⟩
        intro h0'; exact one_ne_zero (congrFun h0' 0)
  have hne : ∀ i : Fin 2, (fiberSlice Z i \ {0}).Nonempty :=
    fun i ↦ ⟨1, by rw [hslice i]; rfl⟩
  have hrepr : ∀ i : Fin 2, convexHull ℝ (fiberSlice Z i \ {0}) =
      {zi | 0 ≤ F0 i *ᵥ zi ∧ (∀ k, 1 ≤ zi ⬝ᵥ fPos i k) ∧ ∀ l, zi ⬝ᵥ fNeg i l ≤ 1} := by
    intro i
    rw [hslice i, convexHull_singleton]
    ext zi
    simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq, F0, fPos, fNeg, Matrix.one_mulVec,
      Pi.le_def, Fin.forall_fin_two, Pi.zero_apply, dotProduct_single, mul_one]
    refine ⟨fun h ↦ by subst h; norm_num, fun ⟨_, ⟨h10, h11⟩, ⟨h20, h21⟩⟩ ↦ ?_⟩
    ext j
    fin_cases j
    · exact le_antisymm h20 h10
    · exact le_antisymm h21 h11
  have hconv := convexHull_deltaPartition_of_fiberSlice_repr hZ h0 hdisj hne hrepr
  refine ⟨hZ, h0, hdisj, hne, hrepr, hconv, ?_⟩
  rw [hconv]
  refine ⟨fun _ ↦ ⟨by norm_num, by norm_num⟩, fun _ ↦ ⟨fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_,
    fun _ _ ↦ ?_⟩, fun c hc ↦ ?_⟩
  · simp only [F0, Matrix.one_mulVec, Pi.zero_apply]; norm_num
  · simp only [fPos, dotProduct_single, mul_one]; norm_num
  · simp only [fNeg, dotProduct_single, mul_one]; norm_num
  · simp only [fPos, fNeg, dotProduct_single, mul_one]; norm_num
  · have hci (i : Fin 2) : c i ≤ 1 / 2 := by
      rcases hc i with h | h | ⟨l, h⟩
      · rw [h]; norm_num
      · rw [h]
      · rw [h]; simp only [fNeg, dotProduct_single, mul_one]; norm_num
    rw [Fin.sum_univ_two]
    linarith [hci 0, hci 1]

end Papers.arxiv_2303_18158
