module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Casini, Rouven Frassek, Cristian
   Giardinà, "Duality for the multispecies stirring process with open boundaries",
   arXiv:2312.15532 (v1), https://arxiv.org/abs/2312.15532. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2312_15532.MatrixProductAnsatz

/-!
# Single-Species Specialization (SSEP)

Formalizes Section 4.5 (*The single species case (SSEP)*) of Francesco Casini, Rouven Frassek,
and Cristian Giardinà, *Duality for the multispecies stirring process with open boundaries*
(`arXiv:2312.15532v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2312_15532.boundarySiteMatrix_ssep`,
  `Papers.arxiv_2312_15532.siteS1_ssep`, `Papers.arxiv_2312_15532.siteS1Inv_ssep`,
  `Papers.arxiv_2312_15532.siteS2_ssep`, `Papers.arxiv_2312_15532.siteS2Inv_ssep`,
  `Papers.arxiv_2312_15532.siteS_ssep`, `Papers.arxiv_2312_15532.siteSInv_ssep`,
  `Papers.arxiv_2312_15532.siteS1_mul_boundarySiteMatrix_mul_siteS1Inv_ssep`,
  `Papers.arxiv_2312_15532.siteS_mul_boundarySiteMatrix_mul_siteSInv_ssep`,
  `Papers.arxiv_2312_15532.siteS_mul_boundarySiteMatrix_self_mul_siteSInv_ssep`: explicit
  $2 \times 2$ boundary Hamiltonians and similarity transformations at $N = 2$.
- `Papers.arxiv_2312_15532.ssepSubsetProduct`,
  `Papers.arxiv_2312_15532.ssep_factorial_ratio_eq_prod`,
  `Papers.arxiv_2312_15532.ssep_correlations_eq`: SSEP subset product factor, factorial ratio
  identity, and closed-form $m$-point steady-state correlations.
- `Papers.arxiv_2312_15532.ssepOccupiedSites`,
  `Papers.arxiv_2312_15532.chainPsiDoublePrime_ssep_eq`: closed-form SSEP ground-state vector
  $|\Psi''\rangle$.
- `Papers.arxiv_2312_15532.ssepPsiPrimePaperFormula`,
  `Papers.arxiv_2312_15532.not_chainPsiPrime_eq_ssepPsiPrimePaperFormula`,
  `Papers.arxiv_2312_15532.chainPsiPrime_ssep_eq`,
  `Papers.arxiv_2312_15532.ssepPsiPaperFormula`,
  `Papers.arxiv_2312_15532.not_chainPsi_eq_ssepPsiPaperFormula`,
  `Papers.arxiv_2312_15532.ssepSubsetSum`,
  `Papers.arxiv_2312_15532.chainPsi_ssep_eq`: counterexamples and sharp corrected closed-form
  formulas for $|\Psi'\rangle$ and $|\Psi\rangle$ in the SSEP specialization.

## Source correspondence

- Section 4.5: `\eqref{correlations-SSEP}`, `\eqref{Gamma-product}`, `\eqref{psiII-SSEP}`,
  `\eqref{PsiI-N2}`, `\eqref{NESS-SSEP}`, and the explicit $2 \times 2$ matrices for
  $H_{\text{left}}$, $H_{\text{right}}$, $\mathcal{S}_1$, $\mathcal{S}_2$, $\mathcal{S}$,
  $H'_{\text{left}}$, $H'_{\text{right}}$, $H''_{\text{left}}$, and $H''_{\text{right}}$.

## Formalization Notes

- In `\eqref{PsiI-N2}` of `arXiv:2312.15532v1`, the exponent on $\beta = \beta_1$ is printed as
  $\beta^{L-q}$ instead of $\beta^{|\boldsymbol{\tau}|-q}$, where $|\boldsymbol{\tau}|$ is the
  number of occupied sites (`not_chainPsiPrime_eq_ssepPsiPrimePaperFormula`, repaired in
  `chainPsiPrime_ssep_eq`).
- In `\eqref{NESS-SSEP}` of `arXiv:2312.15532v1`, the exponent on $\beta = \beta_1$ is printed as
  $\beta^{L-s}$ instead of $\beta^{|\boldsymbol{\tau}|+b-s}$ and the inner summation index set
  is printed as $1 \le \ell_1 < \dots < \ell_s \le |\boldsymbol{\tau}|$ instead of
  $1 \le \ell_1 < \dots < \ell_s \le |\boldsymbol{\tau}| + b$ indexing the ordered union of the
  $|\boldsymbol{\tau}|$ particle coordinates and the $b$ selected hole coordinates
  $q_1 < \dots < q_b$ (`not_chainPsi_eq_ssepPsiPaperFormula`, repaired in `chainPsi_ssep_eq`).
- In `\eqref{Gamma-product}` of `arXiv:2312.15532v1`, the denominator is printed as $(L+2)!$
  rather than $(L+1)!$ (immediately corrected to $(L+1)!$ in the next equation; formalized in
  `ssep_factorial_ratio_eq_prod`).
-/

public section

namespace Papers.arxiv_2312_15532

open Finset BigOperators Matrix

/-! ### 1. Explicit $2 \times 2$ SSEP boundary and similarity matrices (`\label{...}`, §4.5) -/

/-- Explicit $2 \times 2$ single-site boundary matrix at $N = 2$:
$\begin{pmatrix} \alpha_1 - 1 & \alpha_1 \\ \alpha_2 & \alpha_2 - 1 \end{pmatrix}$. -/
theorem boundarySiteMatrix_ssep (α : Fin 2 → ℝ) :
    boundarySiteMatrix α = ![![α 0 - 1, α 0], ![α 1, α 1 - 1]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma holeIdx_two : holeIdx 2 = 1 := rfl

private lemma speciesIdx_two (a : Fin (2 - 1)) : speciesIdx (N := 2) a = 0 :=
  Fin.ext (by have := a.2; simp only [val_speciesIdx, Fin.val_zero]; omega)

/-- Explicit $2 \times 2$ first single-site similarity matrix $\mathcal{S}_1$ at $N = 2$. -/
theorem siteS1_ssep : siteS1 2 = ![![1, 0], ![1, 1]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [holeIdx_two]

/-- Explicit $2 \times 2$ inverse matrix $\mathcal{S}_1^{-1}$ at $N = 2$. -/
theorem siteS1Inv_ssep : siteS1Inv 2 = ![![1, 0], ![-1, 1]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [holeIdx_two, speciesIdx_two]

/-- Explicit $2 \times 2$ second single-site similarity matrix $\mathcal{S}_2$ at $N = 2$. -/
theorem siteS2_ssep (β : Fin 2 → ℝ) : siteS2 β = ![![1, -β 0], ![0, 1]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [holeIdx_two]

/-- Explicit $2 \times 2$ inverse matrix $\mathcal{S}_2^{-1}$ at $N = 2$. -/
theorem siteS2Inv_ssep (β : Fin 2 → ℝ) : siteS2Inv β = ![![1, β 0], ![0, 1]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [holeIdx_two]

/-- Explicit $2 \times 2$ combined similarity matrix $\mathcal{S} = \mathcal{S}_2 \mathcal{S}_1$
at $N = 2$. -/
theorem siteS_ssep (β : Fin 2 → ℝ) : siteS β = ![![1 - β 0, -β 0], ![1, 1]] := by
  rw [siteS_def, siteS2_ssep, siteS1_ssep]
  change Matrix.of ![![1, -β 0], ![0, 1]] * Matrix.of ![![1, 0], ![1, 1]] = _
  ext i j; fin_cases i; all_goals fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- Explicit $2 \times 2$ combined inverse similarity matrix $\mathcal{S}^{-1}$ at $N = 2$ when
$\beta_1 + \beta_2 = 1$. -/
theorem siteSInv_ssep {β : Fin 2 → ℝ} (hβ : β 0 + β 1 = 1) :
    siteSInv β = ![![1, β 0], ![-1, β 1]] := by
  rw [siteSInv_def, siteS1Inv_ssep, siteS2Inv_ssep]
  change Matrix.of ![![1, 0], ![-1, 1]] * Matrix.of ![![1, β 0], ![0, 1]] = _
  ext i j; fin_cases i; all_goals fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  linarith

/-- First single-site boundary conjugation
$\mathcal{S}_1 H_{\text{bnd}}(\alpha) \mathcal{S}_1^{-1} =
\begin{pmatrix} -1 & \alpha_1 \\ 0 & 0 \end{pmatrix}$ at $N = 2$ when $\alpha_1 + \alpha_2 = 1$. -/
theorem siteS1_mul_boundarySiteMatrix_mul_siteS1Inv_ssep {α : Fin 2 → ℝ} (hα : α 0 + α 1 = 1) :
    siteS1 2 * boundarySiteMatrix α * siteS1Inv 2 = ![![-1, α 0], ![0, 0]] := by
  rw [siteS1_ssep, boundarySiteMatrix_ssep, siteS1Inv_ssep]
  change Matrix.of ![![1, 0], ![1, 1]] * Matrix.of ![![α 0 - 1, α 0], ![α 1, α 1 - 1]] *
      Matrix.of ![![1, 0], ![-1, 1]] = _
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linarith

/-- Combined left single-site boundary conjugation
$\mathcal{S} H_{\text{left}}(\alpha) \mathcal{S}^{-1} =
\begin{pmatrix} -1 & \alpha_1 - \beta_1 \\ 0 & 0 \end{pmatrix}$ at $N = 2$ when
$\alpha_1 + \alpha_2 = 1$. -/
theorem siteS_mul_boundarySiteMatrix_mul_siteSInv_ssep {α : Fin 2 → ℝ} (hα : α 0 + α 1 = 1)
    (β : Fin 2 → ℝ) :
    siteS β * boundarySiteMatrix α * siteSInv β = ![![-1, α 0 - β 0], ![0, 0]] := by
  rw [siteS_ssep, boundarySiteMatrix_ssep, siteSInv_def, siteS1Inv_ssep, siteS2Inv_ssep]
  change Matrix.of ![![1 - β 0, -β 0], ![1, 1]] * Matrix.of ![![α 0 - 1, α 0], ![α 1, α 1 - 1]] *
      (Matrix.of ![![1, 0], ![-1, 1]] * Matrix.of ![![1, β 0], ![0, 1]]) = _
  rw [show α 1 = 1 - α 0 by linarith]
  ext i j; fin_cases i
  all_goals fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  all_goals ring

/-- Combined right single-site boundary conjugation
$\mathcal{S} H_{\text{right}}(\beta) \mathcal{S}^{-1} =
\begin{pmatrix} -1 & 0 \\ 0 & 0 \end{pmatrix}$ at $N = 2$ when $\beta_1 + \beta_2 = 1$. -/
theorem siteS_mul_boundarySiteMatrix_self_mul_siteSInv_ssep {β : Fin 2 → ℝ} (hβ : β 0 + β 1 = 1) :
    siteS β * boundarySiteMatrix β * siteSInv β = ![![-1, 0], ![0, 0]] := by
  rw [siteS_mul_boundarySiteMatrix_mul_siteSInv_ssep hβ β, sub_self]

/-! ### 2. SSEP subset product, factorial identity, and closed-form correlations -/

/-- SSEP ordered-subset product factor
$\prod_{k=1}^q \frac{L + 1 - x_{\ell_k} - q + k}{2 + L - k}$ in 1-based site coordinates
$x_{\ell_k}^{\text{1-based}} = (x(\ell_k)).1 + 1$ and $k^{\text{1-based}} = k.1 + 1$. -/
noncomputable def ssepSubsetProduct (L : ℕ) {m q : ℕ} (x : Fin m → Fin L)
    (ℓ : Fin q → Fin m) : ℝ :=
  ∏ k : Fin q,
    ((L + 1 - ((x (ℓ k)).1 + 1 : ℝ) - (q : ℝ) + (k.1 + 1 : ℝ)) /
      (2 + (L : ℝ) - (k.1 + 1 : ℝ)))

theorem ssepSubsetProduct_def (L : ℕ) {m q : ℕ} (x : Fin m → Fin L) (ℓ : Fin q → Fin m) :
    ssepSubsetProduct L x ℓ =
      ∏ k : Fin q,
        ((L + 1 - ((x (ℓ k)).1 + 1 : ℝ) - (q : ℝ) + (k.1 + 1 : ℝ)) /
          (2 + (L : ℝ) - (k.1 + 1 : ℝ))) := by rfl

@[simp, grind =]
theorem ssepSubsetProduct_apply (L : ℕ) {m q : ℕ} (x : Fin m → Fin L) (ℓ : Fin q → Fin m) :
    ssepSubsetProduct L x ℓ =
      ∏ k : Fin q,
        ((L + 1 - ((x (ℓ k)).1 + 1 : ℝ) - (q : ℝ) + (k.1 + 1 : ℝ)) /
          (2 + (L : ℝ) - (k.1 + 1 : ℝ))) := by rfl

/-- Factorial-ratio identity $\frac{(L + 1 - q)!}{(L + 1)!} = \prod_{k=1}^q \frac{1}{2 + L - k}$
for $q \le L + 1$. -/
theorem ssep_factorial_ratio_eq_prod {L q : ℕ} (hq : q ≤ L + 1) :
    (((L + 1 - q).factorial : ℝ) / ((L + 1).factorial : ℝ)) =
      ∏ k : Fin q, (1 / (2 + (L : ℝ) - (k.1 + 1 : ℝ))) := by
  induction q with
  | zero =>
    simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]
  | succ q ih =>
    rw [Fin.prod_univ_castSucc]
    simp_rw [Fin.val_castSucc, Fin.val_last]
    rw [← ih (by omega)]
    have hfac : (L + 1 - q).factorial = (L + 1 - q) * (L + 1 - (q + 1)).factorial := by
      rw [show L + 1 - q = (L + 1 - (q + 1)) + 1 by omega, Nat.factorial_succ]
    have hden : 2 + (L : ℝ) - ((q : ℝ) + 1) = ((L + 1 - q : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : q ≤ L + 1)]; push_cast; ring
    have hne : ((L + 1 - q : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hLfac : ((L + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hfac, hden, Nat.cast_mul]
    field_simp [hne, hLfac]

/-- Set of occupied (particle) sites $\{z \in \{0, \dots, L - 1\} \mid \tau_z = 0\}$ of an SSEP
configuration $\boldsymbol{\tau} \in \{0, 1\}^L$. -/
def ssepOccupiedSites {L : ℕ} (τ : ChainConfig L 2) : Finset (Fin L) :=
  univ.filter fun z ↦ τ z = 0

theorem ssepOccupiedSites_def {L : ℕ} (τ : ChainConfig L 2) :
    ssepOccupiedSites τ = univ.filter fun z ↦ τ z = 0 := by rfl

@[simp, grind =]
theorem mem_ssepOccupiedSites {L : ℕ} {τ : ChainConfig L 2} {z : Fin L} :
    z ∈ ssepOccupiedSites τ ↔ τ z = 0 := by
  simp [ssepOccupiedSites]

/-- Weighted sum over strictly increasing subsets of size $s$ in a finite site set $S$:
$\sum_{s=0}^{|S|} (\alpha_1 - \beta_1)^s \beta_1^{|S|-s}
\sum_{1 \le \ell_1 < \dots < \ell_s \le |S|}
\prod_{k=1}^s \frac{L + 1 - x_{\ell_k} - s + k}{2 + L - k}$,
where $x_1 < \dots < x_{|S|}$ enumerates $S$ in increasing order. -/
noncomputable def ssepSubsetSum (L : ℕ) (α β : Fin 2 → ℝ) (S : Finset (Fin L)) : ℝ :=
  ∑ s : Fin (S.card + 1),
    (α 0 - β 0) ^ s.1 * (β 0) ^ (S.card - s.1) *
      ∑ ℓ ∈ univ.filter (fun ℓ : Fin s.1 → Fin S.card ↦ StrictMono ℓ),
        ssepSubsetProduct L (S.orderEmbOfFin rfl) ℓ

theorem ssepSubsetSum_def (L : ℕ) (α β : Fin 2 → ℝ) (S : Finset (Fin L)) :
    ssepSubsetSum L α β S =
      ∑ s : Fin (S.card + 1),
        (α 0 - β 0) ^ s.1 * (β 0) ^ (S.card - s.1) *
          ∑ ℓ ∈ univ.filter (fun ℓ : Fin s.1 → Fin S.card ↦ StrictMono ℓ),
            ssepSubsetProduct L (S.orderEmbOfFin rfl) ℓ := by rfl

private lemma ssepSubsetSum_eq_of_card_eq {L r : ℕ} (α β : Fin 2 → ℝ) (S : Finset (Fin L))
    (hr : S.card = r) :
    ssepSubsetSum L α β S =
      ∑ s : Fin (r + 1),
        (α 0 - β 0) ^ s.1 * (β 0) ^ (r - s.1) *
          ∑ ℓ ∈ univ.filter (fun ℓ : Fin s.1 → Fin r ↦ StrictMono ℓ),
            ssepSubsetProduct L (fun k : Fin r ↦ S.orderEmbOfFin hr k) ℓ := by
  subst hr; rfl

private lemma strictMono_fin_eq_of_range_eq {r m : ℕ} {f g : Fin r → Fin m}
    (hf : StrictMono f) (hg : StrictMono g) (hrange : univ.image f = univ.image g) :
    f = g := by
  have hle : ∀ {u v : Fin r → Fin m}, StrictMono u → StrictMono v →
      univ.image u = univ.image v → ∀ k : Fin r, (u k).1 ≤ (v k).1 := by
    intro u v hu hv huv k
    by_contra hlt; push Not at hlt
    have hsub : univ.image (fun j : Fin (k.1 + 1) ↦ v (⟨j.1, by omega⟩ : Fin r)) ⊆
        univ.image (fun j : Fin k.1 ↦ u (⟨j.1, by omega⟩ : Fin r)) := by
      intro y hy
      obtain ⟨j, _, rfl⟩ := mem_image.mp hy
      have hj_lt : j.1 < k.1 + 1 := j.2
      have hmem : v (⟨j.1, by omega⟩ : Fin r) ∈ univ.image u := by
        rw [huv]; exact mem_image.mpr ⟨(⟨j.1, by omega⟩ : Fin r), mem_univ _, rfl⟩
      obtain ⟨i, _, hi⟩ := mem_image.mp hmem
      refine mem_image.mpr ⟨(⟨i.1, ?_⟩ : Fin k.1), mem_univ _, hi⟩
      by_contra hik; push Not at hik
      have h1 : (u k).1 ≤ (u i).1 := hu.monotone (Fin.le_def.mpr hik)
      have h2 : (v (⟨j.1, by omega⟩ : Fin r)).1 ≤ (v k).1 :=
        hv.monotone (Fin.le_def.mpr (by dsimp only; omega))
      have hval := congrArg Fin.val hi
      omega
    have hinj1 : Function.Injective (fun j : Fin (k.1 + 1) ↦ v (⟨j.1, by omega⟩ : Fin r)) :=
      fun a b hab ↦ Fin.ext (by
        have h := congrArg Fin.val (hv.injective hab); dsimp only at h; exact h)
    have hinj2 : Function.Injective (fun j : Fin k.1 ↦ u (⟨j.1, by omega⟩ : Fin r)) :=
      fun a b hab ↦ Fin.ext (by
        have h := congrArg Fin.val (hu.injective hab); dsimp only at h; exact h)
    have hcard := card_le_card hsub
    rw [card_image_of_injective _ hinj1, card_image_of_injective _ hinj2] at hcard
    simp at hcard
  funext k; exact Fin.ext (le_antisymm (hle hf hg hrange k) (hle hg hf hrange.symm k))

private lemma fin2_eq_zero_of_ne_hole {A : Fin 2} (hA : A ≠ holeIdx 2) : A = 0 := by
  fin_cases A
  · rfl
  · exact absurd rfl hA

private lemma fin2_eq_hole_of_ne_zero {A : Fin 2} (hA : A ≠ 0) : A = holeIdx 2 := by
  fin_cases A
  · exact absurd rfl hA
  · rfl

private lemma ssepSubsetSum_image_strictMono {L m : ℕ} (α β : Fin 2 → ℝ) {x : Fin m → Fin L}
    (hx : StrictMono x) :
    ssepSubsetSum L α β (univ.image x) =
      ∑ q : Fin (m + 1),
        (α 0 - β 0) ^ q.1 * (β 0) ^ (m - q.1) *
          ∑ ℓ ∈ univ.filter (fun ℓ : Fin q.1 → Fin m ↦ StrictMono ℓ),
            ssepSubsetProduct L x ℓ := by
  have hcard : (univ.image x).card = m := by
    rw [card_image_of_injective _ hx.injective, card_univ, Fintype.card_fin]
  rw [ssepSubsetSum_eq_of_card_eq α β (univ.image x) hcard]
  have hemb : (fun k : Fin m ↦ (univ.image x).orderEmbOfFin hcard k) = x := by
    refine strictMono_fin_eq_of_range_eq ((univ.image x).orderEmbOfFin hcard).strictMono hx ?_
    ext z; simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨k, rfl⟩
      obtain ⟨a, _, ha⟩ := mem_image.mp (orderEmbOfFin_mem (univ.image x) hcard k)
      exact ⟨a, ha⟩
    · rintro ⟨k, rfl⟩
      have hmem : x k ∈ Set.range ((univ.image x).orderEmbOfFin hcard) := by
        rw [range_orderEmbOfFin]; exact mem_image.mpr ⟨k, mem_univ _, rfl⟩
      obtain ⟨i, hi⟩ := hmem; exact ⟨i, hi⟩
  rw [hemb]

/-- Sharp closed-form expression for $|\Psi'\rangle$ in the single-species SSEP ($N = 2$),
correcting the exponent on $\beta_1$ to $|\boldsymbol{\tau}| - q$:
$\Psi'(\boldsymbol{\tau}) = \sum_{q=0}^{|\boldsymbol{\tau}|} (\alpha_1 - \beta_1)^q
\beta_1^{|\boldsymbol{\tau}| - q} \sum_{1 \le \ell_1 < \dots < \ell_q \le |\boldsymbol{\tau}|}
\prod_{k=1}^q \frac{L + 1 - x_{\ell_k} - q + k}{2 + L - k}$. -/
theorem chainPsiPrime_ssep_eq {L : ℕ} (α β : Fin 2 → ℝ) (τ : ChainConfig L 2) :
    chainPsiPrime α β τ =
      ∑ q : Fin ((ssepOccupiedSites τ).card + 1),
        (α 0 - β 0) ^ q.1 * (β 0) ^ ((ssepOccupiedSites τ).card - q.1) *
          ∑ ℓ ∈ univ.filter (fun ℓ : Fin q.1 → Fin (ssepOccupiedSites τ).card ↦ StrictMono ℓ),
            ssepSubsetProduct L ((ssepOccupiedSites τ).orderEmbOfFin rfl) ℓ := by
  rw [chainPsiPrime_eq_abs1]
  let m := (ssepOccupiedSites τ).card
  let x_occ : Fin m ↪o Fin L := (ssepOccupiedSites τ).orderEmbOfFin rfl
  have hm_le : m ≤ L := le_trans (card_le_univ _) (by simp)
  change _ = ∑ q : Fin (m + 1),
    (α 0 - β 0) ^ q.1 * (β 0) ^ (m - q.1) *
      ∑ ℓ ∈ univ.filter (fun ℓ : Fin q.1 → Fin m ↦ StrictMono ℓ),
        ssepSubsetProduct L x_occ ℓ
  conv_rhs => arg 2; ext q; rw [mul_sum]
  rw [Finset.sum_sigma']
  refine sum_bij'
    (fun c' _ ↦
      let T : Finset (Fin m) := univ.filter fun i : Fin m ↦ (c' (x_occ i)).1 = 1
      have hT : T.card < m + 1 := Nat.lt_succ_of_le (le_trans (card_le_univ T) (by simp))
      ⟨⟨T.card, hT⟩, T.orderEmbOfFin rfl⟩)
    (fun p _ z ↦ if z ∈ univ.image (fun k : Fin p.1.1 ↦ x_occ (p.2 k)) then 1 else 0)
    ?_ ?_ ?_ ?_ ?_
  · intro c' _
    simp only [mem_sigma, mem_univ, mem_filter, true_and]
    exact ((univ.filter fun i : Fin m ↦ (c' (x_occ i)).1 = 1).orderEmbOfFin rfl).strictMono
  · intro p _
    simp only [mem_filter, mem_univ, true_and]
    intro z
    by_cases hz : z ∈ univ.image (fun k : Fin p.1.1 ↦ x_occ (p.2 k))
    · obtain ⟨k, _, rfl⟩ := mem_image.mp hz
      have hmem : x_occ (p.2 k) ∈ ssepOccupiedSites τ := orderEmbOfFin_mem _ _ _
      rw [mem_ssepOccupiedSites] at hmem
      simp [hz, hmem, holeIdx_two]
    · simp [hz]
  · intro c' hc'
    simp only [mem_filter, mem_univ, true_and] at hc'
    ext z
    set T : Finset (Fin m) := univ.filter fun i : Fin m ↦ (c' (x_occ i)).1 = 1
    have hrange : univ.image (fun k : Fin T.card ↦ x_occ (T.orderEmbOfFin rfl k)) =
        T.image x_occ := by
      ext y; simp only [mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨T.orderEmbOfFin rfl k, orderEmbOfFin_mem T rfl k, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        have hmem : i ∈ Set.range (T.orderEmbOfFin rfl) := by
          rw [range_orderEmbOfFin]; exact hi
        obtain ⟨k, rfl⟩ := hmem
        exact ⟨k, rfl⟩
    have himg : T.image x_occ = univ.filter fun y : Fin L ↦ (c' y).1 = 1 := by
      ext y
      simp only [T, mem_image, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hy
        have hτ : τ y ≠ holeIdx 2 := by
          have := hc' y; split_ifs at this with hhole
          · omega
          · exact hhole
        have hy_occ : y ∈ ssepOccupiedSites τ :=
          mem_ssepOccupiedSites.mpr (fin2_eq_zero_of_ne_hole hτ)
        have hmem : y ∈ Set.range x_occ := by rw [range_orderEmbOfFin]; exact hy_occ
        obtain ⟨i, rfl⟩ := hmem
        exact ⟨i, hy, rfl⟩
    dsimp only
    simp only [hrange, himg, mem_filter, mem_univ, true_and]
    rcases Fin.exists_fin_two.mp ⟨c' z, rfl⟩ with h | h <;> simp [h]
  · rintro ⟨⟨r, hr⟩, ℓ⟩ hp
    simp only [mem_sigma, mem_univ, mem_filter, true_and] at hp
    set c' : Fin L → Fin 2 :=
      fun z ↦ if z ∈ univ.image (fun k : Fin r ↦ x_occ (ℓ k)) then 1 else 0
    set T : Finset (Fin m) := univ.filter fun i : Fin m ↦ (c' (x_occ i)).1 = 1
    have hT_eq : T = univ.image ℓ := by
      ext i
      simp only [T, c', mem_filter, mem_univ, true_and, mem_image]
      constructor
      · intro hi
        split_ifs at hi with himg
        · obtain ⟨k, hk⟩ := himg
          exact ⟨k, x_occ.injective hk⟩
        · simp at hi
      · rintro ⟨k, rfl⟩
        simp
    have hcard : T.card = r := by
      rw [hT_eq, card_image_of_injective _ hp.injective, card_univ, Fintype.card_fin]
    clear_value T; clear c'
    subst hcard
    refine Sigma.ext rfl (heq_of_eq ?_)
    refine strictMono_fin_eq_of_range_eq (T.orderEmbOfFin rfl).strictMono hp ?_
    ext i; rw [← hT_eq]; simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨k, rfl⟩; exact orderEmbOfFin_mem T rfl k
    · intro hi
      have hmem : i ∈ Set.range (T.orderEmbOfFin rfl) := by
        rw [range_orderEmbOfFin]; exact hi
      obtain ⟨k, rfl⟩ := hmem; exact ⟨k, rfl⟩
  · intro c' hc'
    simp only [mem_filter, mem_univ, true_and] at hc'
    set T : Finset (Fin m) := univ.filter fun i : Fin m ↦ (c' (x_occ i)).1 = 1
    set q : ℕ := T.card
    let ℓ : Fin q → Fin m := T.orderEmbOfFin rfl
    have hq_le_m : q ≤ m := le_trans (card_le_univ T) (by simp)
    have hℓ_mono : StrictMono ℓ := (T.orderEmbOfFin rfl).strictMono
    have hsupp : ∀ z : Fin L, (c' z).1 = 1 ↔ z ∈ univ.image (fun k : Fin q ↦ x_occ (ℓ k)) := by
      intro z
      simp only [mem_image, mem_univ, true_and]
      constructor
      · intro hcz
        have hτ : τ z ≠ holeIdx 2 := by
          have := hc' z; split_ifs at this with hhole
          · omega
          · exact hhole
        have hz_occ : z ∈ ssepOccupiedSites τ :=
          mem_ssepOccupiedSites.mpr (fin2_eq_zero_of_ne_hole hτ)
        have hmem : z ∈ Set.range x_occ := by rw [range_orderEmbOfFin]; exact hz_occ
        obtain ⟨i, rfl⟩ := hmem
        have hiT : i ∈ T := mem_filter.mpr ⟨mem_univ _, hcz⟩
        have hmemT : i ∈ Set.range ℓ := by rw [range_orderEmbOfFin]; exact hiT
        obtain ⟨k, rfl⟩ := hmemT
        exact ⟨k, rfl⟩
      · rintro ⟨k, rfl⟩
        have hkT : ℓ k ∈ T := orderEmbOfFin_mem T rfl k
        exact (mem_filter.mp hkT).2
    have hsum_c : ∑ z : Fin L, (c' z).1 = q := by
      have hbin : ∀ z : Fin L, (c' z).1 =
          if z ∈ univ.image (fun k : Fin q ↦ x_occ (ℓ k)) then 1 else 0 := fun z ↦ by
        have := (c' z).2
        by_cases hz : z ∈ univ.image (fun k : Fin q ↦ x_occ (ℓ k))
        · simp [hz, (hsupp z).mpr hz]
        · have h0 : (c' z).1 ≠ 1 := fun h1 ↦ hz ((hsupp z).mp h1)
          simp [hz]; omega
      simp_rw [hbin, sum_boole, Nat.cast_id]
      have hfilt : (univ.filter fun z : Fin L ↦
          z ∈ univ.image (fun k : Fin q ↦ x_occ (ℓ k))) =
          univ.image (fun k : Fin q ↦ x_occ (ℓ k)) := by ext z; simp
      have hcard_img : (univ.image (fun k : Fin q ↦ x_occ (ℓ k))).card = q := by
        rw [card_image_of_injective _ (fun _ _ h ↦ hℓ_mono.injective (x_occ.injective h)),
          card_univ, Fintype.card_fin]
      rw [hfilt, hcard_img]
    rw [hsum_c, ssep_factorial_ratio_eq_prod (by omega : q ≤ L + 1)]
    have hprod_occ : (∏ z : Fin L,
          ((α (τ z) - β (τ z)) *
            ((1 + (L - z.1 : ℝ)) - ∑ j ∈ univ.filter (z ≤ ·), ((c' j).1 : ℝ))) ^ (c' z).1 *
            β (τ z) ^ (1 - (c' z).1 - if τ z = holeIdx 2 then 1 else 0)) =
        ∏ i : Fin m,
          ((α 0 - β 0) *
            ((1 + (L - (x_occ i).1 : ℝ)) -
              ∑ j ∈ univ.filter (x_occ i ≤ ·), ((c' j).1 : ℝ))) ^ (c' (x_occ i)).1 *
            β 0 ^ (1 - (c' (x_occ i)).1) := by
      rw [← prod_subset (subset_univ (ssepOccupiedSites τ))]
      · have himg_occ : ssepOccupiedSites τ = univ.image x_occ := by
          ext y; simp only [mem_image, mem_univ, true_and]
          constructor
          · intro hy; have hmem : y ∈ Set.range x_occ := by rw [range_orderEmbOfFin]; exact hy
            obtain ⟨i, rfl⟩ := hmem; exact ⟨i, rfl⟩
          · rintro ⟨i, rfl⟩; exact orderEmbOfFin_mem _ rfl i
        rw [himg_occ, prod_image (fun _ _ _ _ h ↦ x_occ.injective h)]
        refine prod_congr rfl fun i _ ↦ ?_
        have hτi : τ (x_occ i) = 0 := mem_ssepOccupiedSites.mp (orderEmbOfFin_mem _ rfl i)
        simp [hτi, holeIdx_two]
      · intro z _ hz_not
        have hτz : τ z = holeIdx 2 :=
          fin2_eq_hole_of_ne_zero fun h0 ↦ hz_not (mem_ssepOccupiedSites.mpr h0)
        have hc0 : (c' z).1 = 0 := by have := hc' z; simp [hτz] at this; omega
        simp [hτz, hc0]
    have hsplit_i : (∏ i : Fin m,
          ((α 0 - β 0) *
            ((1 + (L - (x_occ i).1 : ℝ)) -
              ∑ j ∈ univ.filter (x_occ i ≤ ·), ((c' j).1 : ℝ))) ^ (c' (x_occ i)).1 *
            β 0 ^ (1 - (c' (x_occ i)).1)) =
        (∏ i ∈ univ.image ℓ,
          (α 0 - β 0) *
            ((1 + (L - (x_occ i).1 : ℝ)) -
              ∑ j ∈ univ.filter (x_occ i ≤ ·), ((c' j).1 : ℝ))) *
          (∏ _i ∈ univ \ univ.image ℓ, β 0) := by
      rw [← prod_sdiff (subset_univ (univ.image ℓ)), mul_comm]
      congr 1
      · refine prod_congr rfl fun i hi ↦ ?_
        obtain ⟨k, _, rfl⟩ := mem_image.mp hi
        have hc1 : (c' (x_occ (ℓ k))).1 = 1 :=
          (hsupp _).mpr (mem_image.mpr ⟨k, mem_univ _, rfl⟩)
        simp [hc1]
      · refine prod_congr rfl fun i hi ↦ ?_
        rw [mem_sdiff] at hi
        have hc0 : (c' (x_occ i)).1 = 0 := by
          have hne1 : (c' (x_occ i)).1 ≠ 1 := fun h1 ↦ by
            obtain ⟨k, _, hk⟩ := mem_image.mp ((hsupp _).mp h1)
            exact hi.2 (mem_image.mpr ⟨k, mem_univ _, x_occ.injective hk⟩)
          have := (c' (x_occ i)).2; omega
        simp [hc0]
    rw [hprod_occ, hsplit_i, prod_image (fun _ _ _ _ h ↦ hℓ_mono.injective h), prod_const,
      card_sdiff_of_subset (subset_univ (univ.image ℓ)),
      card_image_of_injective _ hℓ_mono.injective]
    simp only [Finset.card_univ, Fintype.card_fin]
    have hterm : ∀ k : Fin q,
        (α 0 - β 0) *
          ((1 + (L - (x_occ (ℓ k)).1 : ℝ)) -
            ∑ j ∈ univ.filter (x_occ (ℓ k) ≤ ·), ((c' j).1 : ℝ)) =
        (α 0 - β 0) *
          (L + 1 - ((x_occ (ℓ k)).1 + 1 : ℝ) - (q : ℝ) + (k.1 + 1 : ℝ)) := by
      intro k
      congr 1
      have hbin : ∀ j : Fin L, ((c' j).1 : ℝ) =
          if j ∈ univ.image (fun r : Fin q ↦ x_occ (ℓ r)) then 1 else 0 := fun j ↦ by
        have := (c' j).2
        by_cases hj : j ∈ univ.image (fun r : Fin q ↦ x_occ (ℓ r))
        · simp [hj, (hsupp j).mpr hj]
        · have h0 : (c' j).1 ≠ 1 := fun h1 ↦ hj ((hsupp j).mp h1)
          simp [hj]; omega
      simp_rw [hbin, sum_boole]
      have hfilt_tail : ((univ.filter (x_occ (ℓ k) ≤ ·)).filter fun j : Fin L ↦
          j ∈ univ.image (fun r : Fin q ↦ x_occ (ℓ r))) =
          (Ici k).image (fun r : Fin q ↦ x_occ (ℓ r)) := by
        ext j
        simp only [mem_filter, mem_univ, true_and, mem_image, mem_Ici]
        constructor
        · rintro ⟨hle, r, rfl⟩
          exact ⟨r, hℓ_mono.le_iff_le.mp (x_occ.le_iff_le.mp hle), rfl⟩
        · rintro ⟨r, hkr, rfl⟩
          exact ⟨x_occ.le_iff_le.mpr (hℓ_mono.le_iff_le.mpr hkr), r, rfl⟩
      have hcard_tail : (((univ.filter (x_occ (ℓ k) ≤ ·)).filter fun j : Fin L ↦
          j ∈ univ.image (fun r : Fin q ↦ x_occ (ℓ r))).card : ℝ) =
          (q : ℝ) - (k.1 : ℝ) := by
        have hcard_img : ((Ici k).image (fun r : Fin q ↦ x_occ (ℓ r))).card = (Ici k).card :=
          card_image_of_injective _ (fun _ _ h ↦ hℓ_mono.injective (x_occ.injective h))
        rw [hfilt_tail, hcard_img, Fin.card_Ici, Nat.cast_sub (Nat.le_of_lt k.2)]
      rw [hcard_tail]
      ring
    simp_rw [hterm, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
      ssepSubsetProduct_apply]
    rw [← mul_assoc, mul_left_comm (∏ _ : Fin q, (1 / _)), ← prod_mul_distrib]
    have hfrac : ∀ k : Fin q,
        (1 / (2 + (L : ℝ) - (k.1 + 1 : ℝ))) *
          (L + 1 - ((x_occ (ℓ k)).1 + 1 : ℝ) - (q : ℝ) + (k.1 + 1 : ℝ)) =
        ((L + 1 - ((x_occ (ℓ k)).1 + 1 : ℝ) - (q : ℝ) + (k.1 + 1 : ℝ)) /
          (2 + (L : ℝ) - (k.1 + 1 : ℝ))) := fun k ↦ by ring
    simp_rw [hfrac]
    ring

/-- Equivalence between `chainPsiPrime` at $N = 2$ and `ssepSubsetSum` on `ssepOccupiedSites τ`. -/
theorem chainPsiPrime_ssep_eq_ssepSubsetSum {L : ℕ} (α β : Fin 2 → ℝ) (τ : ChainConfig L 2) :
    chainPsiPrime α β τ = ssepSubsetSum L α β (ssepOccupiedSites τ) :=
  chainPsiPrime_ssep_eq α β τ

/-- Closed-form $m$-point steady-state correlations of the open single-species SSEP for any
strictly increasing tuple of sites $0 \le x_1 < \dots < x_m \le L - 1$:
$\sum_{\boldsymbol{\tau}} (\prod_{k=1}^m \mathbf{1}_{\{\tau_{x_k} = 0\}}) \Psi(\boldsymbol{\tau}) =
\sum_{q=0}^m (\alpha_1 - \beta_1)^q \beta_1^{m - q}
\sum_{1 \le \ell_1 < \dots < \ell_q \le m}
\prod_{k=1}^q \frac{L + 1 - x_{\ell_k} - q + k}{2 + L - k}$. -/
theorem ssep_correlations_eq {L m : ℕ} (α β : Fin 2 → ℝ) {x : Fin m → Fin L}
    (hx : StrictMono x) :
    ∑ τ : ChainConfig L 2,
      (∏ k : Fin m, if τ (x k) = 0 then (1 : ℝ) else 0) * chainPsi α β τ =
      ∑ q : Fin (m + 1),
        (α 0 - β 0) ^ q.1 * (β 0) ^ (m - q.1) *
          ∑ ℓ ∈ univ.filter (fun ℓ : Fin q.1 → Fin m ↦ StrictMono ℓ),
            ssepSubsetProduct L x ℓ := by
  let τ_x : ChainConfig L 2 := fun z ↦ if z ∈ univ.image x then 0 else 1
  have hS1 : ∀ σ : ChainConfig L 2,
      chainS1 L 2 τ_x σ = ∏ k : Fin m, if σ (x k) = 0 then (1 : ℝ) else 0 := by
    intro σ
    rw [chainS1_apply, ← prod_subset (subset_univ (univ.image x)),
      prod_image (fun _ _ _ _ h ↦ hx.injective h)]
    · refine prod_congr rfl fun k _ ↦ ?_
      have hτ : τ_x (x k) = 0 := by simp [τ_x]
      have hne : (0 : Fin 2) ≠ holeIdx 2 := by decide
      simp [hτ, hne, eq_comm]
    · intro z _ hz
      have hτ : τ_x z = holeIdx 2 := by
        dsimp [τ_x]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hz]; rfl
      simp [hτ]
  have hcorr : (∑ σ : ChainConfig L 2,
      (∏ k : Fin m, if σ (x k) = 0 then (1 : ℝ) else 0) * chainPsi α β σ) =
      chainPsiPrime α β τ_x := by
    simp_rw [← hS1]
    exact congrFun (chainS1_mulVec_chainPsi (L := L) α β) τ_x
  have hocc : ssepOccupiedSites τ_x = univ.image x := by
    ext z; simp [ssepOccupiedSites, τ_x]
  rw [hcorr, chainPsiPrime_ssep_eq_ssepSubsetSum, hocc, ssepSubsetSum_image_strictMono α β hx]

/-! ### 3. Closed-form ground-state vector $|\Psi''\rangle$ in SSEP -/

/-- Closed-form component of $|\Psi''\rangle$ in the single-species SSEP ($N = 2$): for any
configuration $\boldsymbol{\tau} \in \{0, 1\}^L$ with $q = |\boldsymbol{\tau}|$ occupied sites
$0 \le \ell_1 < \dots < \ell_q \le L - 1$,
$\Psi''(\boldsymbol{\tau}) = (\alpha_1 - \beta_1)^q
\prod_{k=1}^q \frac{1 + L - \ell_k - q + k}{2 + L - k}$. -/
theorem chainPsiDoublePrime_ssep_eq {L : ℕ} (α β : Fin 2 → ℝ) (τ : ChainConfig L 2) :
    chainPsiDoublePrime α β τ =
      (α 0 - β 0) ^ (ssepOccupiedSites τ).card *
        ∏ k : Fin (ssepOccupiedSites τ).card,
          ((1 + (L : ℝ) - (((ssepOccupiedSites τ).orderEmbOfFin rfl k).1 + 1 : ℝ) -
              ((ssepOccupiedSites τ).card : ℝ) + (k.1 + 1 : ℝ)) /
            (2 + (L : ℝ) - (k.1 + 1 : ℝ))) := by
  let q := (ssepOccupiedSites τ).card
  let ℓ : Fin q ↪o Fin L := (ssepOccupiedSites τ).orderEmbOfFin rfl
  have hq_le : q ≤ L := le_trans (card_le_univ _) (by simp)
  rw [chainPsiDoublePrime_eq_resulEsteady]
  have hholes_eq : (univ.filter fun z : Fin L ↦ τ z = holeIdx 2) =
      univ \ ssepOccupiedSites τ := by
    ext z; simp only [mem_filter, mem_univ, true_and, mem_sdiff, mem_ssepOccupiedSites]
    rcases Fin.exists_fin_two.mp ⟨τ z, rfl⟩ with h | h <;> simp [h, holeIdx_two]
  have hholes_card : 1 + (univ.filter fun z : Fin L ↦ τ z = holeIdx 2).card = L + 1 - q := by
    rw [hholes_eq, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    omega
  rw [hholes_card, ssep_factorial_ratio_eq_prod (by omega : q ≤ L + 1)]
  have hprod : (∏ z : Fin L,
        (α (τ z) - β (τ z)) ^ (1 - if τ z = holeIdx 2 then 1 else 0) *
          (1 + ((univ.filter fun j : Fin L ↦ z ≤ j ∧ τ j = holeIdx 2).card : ℝ)) ^
            (1 - if τ z = holeIdx 2 then 1 else 0)) =
      ∏ k : Fin q,
        (α 0 - β 0) *
          (1 + (L : ℝ) - ((ℓ k).1 + 1 : ℝ) - (q : ℝ) + (k.1 + 1 : ℝ)) := by
    rw [← prod_subset (subset_univ (ssepOccupiedSites τ))]
    · have himg : ssepOccupiedSites τ = univ.image ℓ := by
        ext z; simp only [mem_image, mem_univ, true_and]
        constructor
        · intro hz; have hmem : z ∈ Set.range ℓ := by rw [range_orderEmbOfFin]; exact hz
          obtain ⟨k, rfl⟩ := hmem; exact ⟨k, rfl⟩
        · rintro ⟨k, rfl⟩; exact orderEmbOfFin_mem _ rfl k
      rw [himg, prod_image (fun _ _ _ _ h ↦ ℓ.injective h)]
      refine prod_congr rfl fun k _ ↦ ?_
      have hτk : τ (ℓ k) = 0 := mem_ssepOccupiedSites.mp (orderEmbOfFin_mem _ rfl k)
      have htail_part : (univ.filter fun j : Fin L ↦ ℓ k ≤ j ∧ τ j = 0).card +
          (univ.filter fun j : Fin L ↦ ℓ k ≤ j ∧ τ j = holeIdx 2).card = L - (ℓ k).1 := by
        have hdisj : Disjoint (univ.filter fun j : Fin L ↦ ℓ k ≤ j ∧ τ j = 0)
            (univ.filter fun j : Fin L ↦ ℓ k ≤ j ∧ τ j = holeIdx 2) := by
          rw [disjoint_left]; intro j hj1 hj2
          simp only [mem_filter] at hj1 hj2; rw [hj1.2.2] at hj2; exact absurd hj2.2.2 (by decide)
        have hunion : (univ.filter fun j : Fin L ↦ ℓ k ≤ j ∧ τ j = 0) ∪
            (univ.filter fun j : Fin L ↦ ℓ k ≤ j ∧ τ j = holeIdx 2) = Ici (ℓ k) := by
          ext j; simp only [mem_union, mem_filter, mem_univ, true_and, mem_Ici]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro h; rcases Fin.exists_fin_two.mp ⟨τ j, rfl⟩ with hj | hj
            · exact Or.inl ⟨h, hj⟩
            · exact Or.inr ⟨h, hj⟩
        rw [← card_union_of_disjoint hdisj, hunion, Fin.card_Ici]
      have hocc_tail : (univ.filter fun j : Fin L ↦ ℓ k ≤ j ∧ τ j = 0) =
          (Ici k).image ℓ := by
        ext j; simp only [mem_filter, mem_univ, true_and, mem_image, mem_Ici]
        constructor
        · rintro ⟨hle, hj0⟩
          have hmem : j ∈ Set.range ℓ := by
            rw [range_orderEmbOfFin]; exact mem_ssepOccupiedSites.mpr hj0
          obtain ⟨r, rfl⟩ := hmem
          exact ⟨r, ℓ.le_iff_le.mp hle, rfl⟩
        · rintro ⟨r, hkr, rfl⟩
          exact ⟨ℓ.le_iff_le.mpr hkr, mem_ssepOccupiedSites.mp (orderEmbOfFin_mem _ rfl r)⟩
      have hocc_card : (univ.filter fun j : Fin L ↦ ℓ k ≤ j ∧ τ j = 0).card = q - k.1 := by
        rw [hocc_tail, card_image_of_injective _ ℓ.injective, Fin.card_Ici]
      have hhole_tail : ((univ.filter fun j : Fin L ↦ ℓ k ≤ j ∧ τ j = holeIdx 2).card : ℝ) =
          ((L - (ℓ k).1) - (q - k.1) : ℕ) := by
        congr 1; omega
      have hsub1 : q - k.1 ≤ L - (ℓ k).1 := by omega
      simp only [hτk, show (0 : Fin 2) ≠ holeIdx 2 by decide, ↓reduceIte, Nat.sub_zero, pow_one,
        hhole_tail, Nat.cast_sub hsub1, Nat.cast_sub (Nat.le_of_lt (ℓ k).2),
        Nat.cast_sub (Nat.le_of_lt k.2)]
      congr 1; ring
    · intro z _ hz
      have hτz : τ z = holeIdx 2 :=
        fin2_eq_hole_of_ne_zero fun h0 ↦ hz (mem_ssepOccupiedSites.mpr h0)
      simp [hτz]
  rw [hprod, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
    mul_comm (∏ k : Fin q, (1 / _)), mul_assoc, ← prod_mul_distrib]
  congr 1; refine prod_congr rfl fun k _ ↦ ?_; ring

/-! ### 4. Source discrepancy counterexamples and repaired steady-state formulas -/

/-- Literal formula for $\Psi'(\boldsymbol{\tau})$ at $N = 2$ as printed in `arXiv:2312.15532v1`,
with exponent $\beta_1^{L - q}$ instead of $\beta_1^{|\boldsymbol{\tau}| - q}$. -/
noncomputable def ssepPsiPrimePaperFormula {L : ℕ} (α β : Fin 2 → ℝ) (τ : ChainConfig L 2) : ℝ :=
  ∑ q : Fin ((ssepOccupiedSites τ).card + 1),
    (α 0 - β 0) ^ q.1 * (β 0) ^ (L - q.1) *
      ∑ ℓ ∈ univ.filter (fun ℓ : Fin q.1 → Fin (ssepOccupiedSites τ).card ↦ StrictMono ℓ),
        ssepSubsetProduct L ((ssepOccupiedSites τ).orderEmbOfFin rfl) ℓ

theorem ssepPsiPrimePaperFormula_def {L : ℕ} (α β : Fin 2 → ℝ) (τ : ChainConfig L 2) :
    ssepPsiPrimePaperFormula α β τ =
      ∑ q : Fin ((ssepOccupiedSites τ).card + 1),
        (α 0 - β 0) ^ q.1 * (β 0) ^ (L - q.1) *
          ∑ ℓ ∈ univ.filter (fun ℓ : Fin q.1 → Fin (ssepOccupiedSites τ).card ↦ StrictMono ℓ),
            ssepSubsetProduct L ((ssepOccupiedSites τ).orderEmbOfFin rfl) ℓ := by rfl

private lemma ssepSubsetSum_empty (L : ℕ) (α β : Fin 2 → ℝ) :
    ssepSubsetSum L α β ∅ = 1 := by
  have hu : (univ.filter fun ℓ : Fin 0 → Fin 0 ↦ StrictMono ℓ) = {Fin.elim0} := by
    ext ℓ; simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun _ ↦ funext fun x ↦ Fin.elim0 x, fun _ x ↦ Fin.elim0 x⟩
  rw [ssepSubsetSum_eq_of_card_eq α β ∅ card_empty, Fin.sum_univ_one]
  simp only [Fin.val_zero]; rw [hu]; simp

private lemma ssepSubsetSum_singleton (L : ℕ) (α β : Fin 2 → ℝ) (x₀ : Fin L) :
    ssepSubsetSum L α β {x₀} =
      β 0 + (α 0 - β 0) * ((L - x₀.1 : ℝ) / (L + 1 : ℝ)) := by
  have hx0 : ({x₀} : Finset (Fin L)).orderEmbOfFin (card_singleton x₀) (0 : Fin 1) = x₀ := by
    have hm := orderEmbOfFin_mem ({x₀} : Finset (Fin L)) (card_singleton x₀) (0 : Fin 1)
    rw [mem_singleton] at hm; exact hm
  have hu0 : (univ.filter fun ℓ : Fin 0 → Fin 1 ↦ StrictMono ℓ) = {Fin.elim0} := by
    ext ℓ; simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun _ ↦ funext fun x ↦ Fin.elim0 x, fun _ x ↦ Fin.elim0 x⟩
  have hu1 : (univ.filter fun ℓ : Fin 1 → Fin 1 ↦ StrictMono ℓ) = {fun _ ↦ 0} := by
    ext ℓ; simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun _ ↦ funext fun x ↦ Subsingleton.elim _ _,
      fun _ a b hab ↦ absurd (Subsingleton.elim a b ▸ hab) (lt_irrefl _)⟩
  rw [ssepSubsetSum_eq_of_card_eq α β {x₀} (card_singleton x₀), Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one]; rw [hu0, hu1]
  simp only [pow_zero, pow_one, Nat.sub_zero, Nat.sub_self, one_mul, mul_one, sum_singleton,
    ssepSubsetProduct_apply, univ_eq_empty, prod_empty, Fin.prod_univ_one, hx0,
    Fin.val_zero, Nat.cast_zero, sub_zero]
  ring

private lemma ssepSubsetSum_univ_two (α β : Fin 2 → ℝ) :
    ssepSubsetSum 2 α β univ =
      (β 0) ^ 2 + (α 0 - β 0) * β 0 * (2 / 3 + 1 / 3) +
        (α 0 - β 0) ^ 2 * ((1 / 3) * (1 / 2)) := by
  have hc : (univ : Finset (Fin 2)).card = 2 := by rw [card_univ, Fintype.card_fin]
  rw [ssepSubsetSum_eq_of_card_eq α β univ hc]
  have hlt01 : ((univ : Finset (Fin 2)).orderEmbOfFin hc 0).1 <
      ((univ : Finset (Fin 2)).orderEmbOfFin hc 1).1 :=
    ((univ : Finset (Fin 2)).orderEmbOfFin hc).strictMono (by decide : (0 : Fin 2) < 1)
  have hb0 := ((univ : Finset (Fin 2)).orderEmbOfFin hc 0).2
  have hb1 := ((univ : Finset (Fin 2)).orderEmbOfFin hc 1).2
  have hx0 : (univ : Finset (Fin 2)).orderEmbOfFin hc 0 = 0 := Fin.ext (by omega)
  have hx1 : (univ : Finset (Fin 2)).orderEmbOfFin hc 1 = 1 := Fin.ext (by omega)
  have hu0 : (univ.filter fun ℓ : Fin 0 → Fin 2 ↦ StrictMono ℓ) = {Fin.elim0} := by
    ext ℓ; simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun _ ↦ funext fun x ↦ Fin.elim0 x, fun _ x ↦ Fin.elim0 x⟩
  have hu1 : (univ.filter fun ℓ : Fin 1 → Fin 2 ↦ StrictMono ℓ) = {fun _ ↦ 0, fun _ ↦ 1} := by
    ext ℓ; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    refine ⟨fun _ ↦ ?_, ?_⟩
    · rcases Fin.exists_fin_two.mp ⟨ℓ 0, rfl⟩ with h0 | h0
      · exact Or.inl (funext fun x ↦ by fin_cases x; exact h0)
      · exact Or.inr (funext fun x ↦ by fin_cases x; exact h0)
    · rintro (rfl | rfl) <;> intro a b hab <;> fin_cases a <;> fin_cases b <;>
        exact absurd hab (lt_irrefl _)
  have hu2 : (univ.filter fun ℓ : Fin 2 → Fin 2 ↦ StrictMono ℓ) = {id} := by
    ext ℓ; simp only [mem_filter, mem_univ, true_and, mem_singleton]
    refine ⟨fun hℓ ↦ ?_, fun h ↦ h ▸ strictMono_id⟩
    have hlt : (ℓ 0).1 < (ℓ 1).1 := hℓ (by decide : (0 : Fin 2) < 1)
    have h0 := (ℓ 0).2; have h1 := (ℓ 1).2
    ext i; fin_cases i <;> simp <;> omega
  rw [Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
    Nat.sub_zero, Nat.sub_self, one_mul, mul_one, hu0, hu1, hu2, sum_singleton,
    sum_pair (by decide : (fun _ : Fin 1 ↦ (0 : Fin 2)) ≠ fun _ ↦ 1),
    ssepSubsetProduct_apply, univ_eq_empty, prod_empty, Fin.prod_univ_one,
    Fin.prod_univ_two, id_eq, hx0, hx1]
  norm_num

/-- Counterexample showing that the literal printed exponent $\beta_1^{L - q}$ in
`ssepPsiPrimePaperFormula` disagrees with `chainPsiPrime` even for strictly positive normalized
SSEP rates ($L = 2$, $\alpha = (1/2, 1/2)$, $\beta = (1/3, 2/3)$, $\boldsymbol{\tau} = (1, 1)$). -/
theorem not_chainPsiPrime_eq_ssepPsiPrimePaperFormula :
    ∃ (L : ℕ) (α β : Fin 2 → ℝ) (τ : ChainConfig L 2),
      (∀ A : Fin 2, 0 < α A) ∧ (∀ A : Fin 2, 0 < β A) ∧
      (∑ A : Fin 2, α A = 1) ∧ (∑ A : Fin 2, β A = 1) ∧
      chainPsiPrime α β τ ≠ ssepPsiPrimePaperFormula α β τ := by
  refine ⟨2, ![1 / 2, 1 / 2], ![1 / 3, 2 / 3], fun _ ↦ 1, ?_, ?_, ?_, ?_, ?_⟩
  · intro A; fin_cases A <;> norm_num
  · intro A; fin_cases A <;> norm_num
  · rw [Fin.sum_univ_two]; norm_num
  · rw [Fin.sum_univ_two]; norm_num
  · set α : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    set β : Fin 2 → ℝ := ![1 / 3, 2 / 3]
    set τ : ChainConfig 2 2 := fun _ ↦ 1
    have hocc : ssepOccupiedSites τ = ∅ := by ext z; simp [ssepOccupiedSites, τ]
    have h1 : chainPsiPrime α β τ = 1 := by
      rw [chainPsiPrime_ssep_eq_ssepSubsetSum, hocc, ssepSubsetSum_empty]
    have h2 : ssepPsiPrimePaperFormula α β τ = 1 / 9 := by
      rw [ssepPsiPrimePaperFormula_def]
      have hcard : (ssepOccupiedSites τ).card = 0 := by rw [hocc, card_empty]
      have hu : (univ.filter fun ℓ : Fin 0 → Fin (ssepOccupiedSites τ).card ↦ StrictMono ℓ) =
          {Fin.elim0} := by
        ext ℓ; simp only [mem_filter, mem_univ, true_and, mem_singleton]
        exact ⟨fun _ ↦ funext fun x ↦ Fin.elim0 x, fun _ x ↦ Fin.elim0 x⟩
      have h0 : ∀ q : Fin ((ssepOccupiedSites τ).card + 1), q = ⟨0, by omega⟩ := fun q ↦
        Fin.ext (by have := q.2; omega)
      rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · simp [hu, β]; norm_num
      · intro q _ hq; exact absurd (h0 q) hq
      · intro hmem; exact absurd (mem_univ _) hmem
    rw [h1, h2]; norm_num

/-- Sharp repaired closed-form formula for $|\Psi\rangle$ in the single-species SSEP ($N = 2$):
$\Psi(\boldsymbol{\tau}) = \sum_{b=0}^L (-1)^b \sum_{1 \le q_1 < \dots < q_b \le L}
(\prod_{k=1}^b \delta_{\tau_{q_k}, 1}) \sum_{s=0}^{|\boldsymbol{\tau}| + b}
(\alpha_1 - \beta_1)^s \beta_1^{|\boldsymbol{\tau}| + b - s}
\sum_{1 \le \ell_1 < \dots < \ell_s \le |\boldsymbol{\tau}| + b}
\prod_{k=1}^s \frac{L + 1 - x_{\ell_k} - s + k}{2 + L - k}$,
where $x_1 < \dots < x_{|\boldsymbol{\tau}|+b}$ enumerates the ordered union of the occupied
sites of $\boldsymbol{\tau}$ and the selected hole sites $\{q_1, \dots, q_b\}$. -/
theorem chainPsi_ssep_eq {L : ℕ} (α β : Fin 2 → ℝ) (τ : ChainConfig L 2) :
    chainPsi α β τ =
      ∑ b : Fin (L + 1),
        (-1 : ℝ) ^ b.1 *
          ∑ q ∈ univ.filter (fun q : Fin b.1 → Fin L ↦ StrictMono q),
            (∏ k : Fin b.1, if τ (q k) = 1 then (1 : ℝ) else 0) *
              ssepSubsetSum L α β (ssepOccupiedSites τ ∪ univ.image q) := by
  rw [chainPsi_eq_chainS1Inv_mulVec_chainPsiPrime, mulVec, dotProduct]
  have hS1Inv_zero : ∀ σ : ChainConfig L 2, ¬ ssepOccupiedSites τ ⊆ ssepOccupiedSites σ →
      chainS1Inv L 2 τ σ = 0 := by
    intro σ hnot
    rw [subset_iff] at hnot
    push Not at hnot
    obtain ⟨z, hz1, hz2⟩ := hnot
    rw [mem_ssepOccupiedSites] at hz1 hz2
    have hσz : σ z = 1 := by
      rcases Fin.exists_fin_two.mp ⟨σ z, rfl⟩ with h0 | h1
      · exact absurd h0 hz2
      · exact h1
    rw [chainS1Inv_apply]
    exact prod_eq_zero (mem_univ z) (by simp [hz1, hσz, holeIdx_two])
  have hS1Inv_sub : ∀ σ : ChainConfig L 2, ssepOccupiedSites τ ⊆ ssepOccupiedSites σ →
      chainS1Inv L 2 τ σ = (-1 : ℝ) ^ (ssepOccupiedSites σ \ ssepOccupiedSites τ).card := by
    intro σ hsub
    rw [chainS1Inv_apply]
    have hfac : ∀ z : Fin L,
        ((if τ z = σ z then (1 : ℝ) else 0) -
          (if τ z = holeIdx 2 then 1 else 0) *
            ∑ a : Fin 1, if σ z = speciesIdx a then 1 else 0) =
        if z ∈ ssepOccupiedSites σ \ ssepOccupiedSites τ then -1 else 1 := fun z ↦ by
      simp only [mem_sdiff, mem_ssepOccupiedSites, Fin.sum_univ_one]
      rcases Fin.exists_fin_two.mp ⟨τ z, rfl⟩ with hτ | hτ <;>
        rcases Fin.exists_fin_two.mp ⟨σ z, rfl⟩ with hσ | hσ
      · simp [hτ, hσ, holeIdx_two]
      · have := hsub (mem_ssepOccupiedSites.mpr hτ)
        rw [mem_ssepOccupiedSites, hσ] at this; exact absurd this (by decide)
      · simp [hτ, hσ, holeIdx_two, speciesIdx_two]
      · simp [hτ, hσ, holeIdx_two, speciesIdx_two]
    simp_rw [hfac, prod_ite, prod_const, one_pow, mul_one]
    congr 2; ext z; simp only [mem_filter, mem_univ, true_and]
  rw [← sum_subset (subset_univ (univ.filter fun σ : ChainConfig L 2 ↦
      ssepOccupiedSites τ ⊆ ssepOccupiedSites σ)) (fun σ _ hσ ↦ by
    rw [mem_filter] at hσ
    exact mul_eq_zero_of_left (hS1Inv_zero σ (fun hsub ↦ hσ ⟨mem_univ _, hsub⟩)) _)]
  conv_rhs => arg 2; ext b; rw [mul_sum]
  rw [Finset.sum_sigma']
  have hrhs_restrict :
      (∑ p ∈ (univ : Finset (Fin (L + 1))).sigma (fun b ↦
          univ.filter fun q : Fin b.1 → Fin L ↦ StrictMono q),
        (-1 : ℝ) ^ p.1.1 *
          ((∏ k : Fin p.1.1, if τ (p.2 k) = 1 then (1 : ℝ) else 0) *
            ssepSubsetSum L α β (ssepOccupiedSites τ ∪ univ.image p.2))) =
      ∑ p ∈ (univ : Finset (Fin (L + 1))).sigma (fun b ↦
          univ.filter fun q : Fin b.1 → Fin L ↦ StrictMono q ∧ ∀ k : Fin b.1, τ (q k) = 1),
        (-1 : ℝ) ^ p.1.1 * ssepSubsetSum L α β (ssepOccupiedSites τ ∪ univ.image p.2) := by
    have hsub_sigma :
        (univ : Finset (Fin (L + 1))).sigma (fun b ↦
          univ.filter fun q : Fin b.1 → Fin L ↦ StrictMono q ∧ ∀ k : Fin b.1, τ (q k) = 1) ⊆
        (univ : Finset (Fin (L + 1))).sigma (fun b ↦
          univ.filter fun q : Fin b.1 → Fin L ↦ StrictMono q) := by
      intro p hp
      simp only [mem_sigma, mem_univ, mem_filter, true_and] at hp ⊢
      exact hp.1
    rw [← sum_subset hsub_sigma]
    · refine sum_congr rfl fun p hp ↦ ?_
      simp only [mem_sigma, mem_univ, mem_filter, true_and] at hp
      have hprod1 : (∏ k : Fin p.1.1, if τ (p.2 k) = 1 then (1 : ℝ) else 0) = 1 :=
        prod_eq_one fun k _ ↦ by simp [hp.2 k]
      rw [hprod1, one_mul]
    · intro p hp1 hp2
      simp only [mem_sigma, mem_univ, mem_filter, true_and, not_and] at hp1 hp2
      have hnot := hp2 hp1
      rw [not_forall] at hnot
      obtain ⟨k, hk⟩ := hnot
      have hprod0 : (∏ k : Fin p.1.1, if τ (p.2 k) = 1 then (1 : ℝ) else 0) = 0 :=
        prod_eq_zero (mem_univ k) (by simp [hk])
      rw [hprod0, zero_mul, mul_zero]
  rw [hrhs_restrict]
  refine sum_bij'
    (fun σ _ ↦
      let B : Finset (Fin L) := ssepOccupiedSites σ \ ssepOccupiedSites τ
      have hB : B.card < L + 1 := Nat.lt_succ_of_le (le_trans (card_le_univ B) (by simp))
      ⟨⟨B.card, hB⟩, B.orderEmbOfFin rfl⟩)
    (fun p _ z ↦ if z ∈ ssepOccupiedSites τ ∪ univ.image p.2 then 0 else 1)
    ?_ ?_ ?_ ?_ ?_
  · intro σ _
    simp only [mem_sigma, mem_univ, mem_filter, true_and]
    refine ⟨((ssepOccupiedSites σ \ ssepOccupiedSites τ).orderEmbOfFin rfl).strictMono, fun k ↦ ?_⟩
    have hk := orderEmbOfFin_mem (ssepOccupiedSites σ \ ssepOccupiedSites τ) rfl k
    rw [mem_sdiff] at hk
    rcases Fin.exists_fin_two.mp
        ⟨τ ((ssepOccupiedSites σ \ ssepOccupiedSites τ).orderEmbOfFin rfl k), rfl⟩ with h | h
    · exact absurd (mem_ssepOccupiedSites.mpr h) hk.2
    · exact h
  · intro p _
    simp only [mem_filter, mem_univ, true_and]
    intro z hz
    rw [mem_ssepOccupiedSites] at hz ⊢
    simp [hz]
  · intro σ hσ
    simp only [mem_filter, mem_univ, true_and] at hσ
    set B := ssepOccupiedSites σ \ ssepOccupiedSites τ
    have hrange : univ.image (B.orderEmbOfFin rfl) = B := by
      ext z; simp only [mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨k, rfl⟩; exact orderEmbOfFin_mem B rfl k
      · intro hz; have hmem : z ∈ Set.range (B.orderEmbOfFin rfl) := by
          rw [range_orderEmbOfFin]; exact hz
        obtain ⟨k, rfl⟩ := hmem; exact ⟨k, rfl⟩
    have hunion : ssepOccupiedSites τ ∪ B = ssepOccupiedSites σ := union_sdiff_of_subset hσ
    ext z
    dsimp only
    rw [hrange]
    have hmem_iff : z ∈ ssepOccupiedSites τ ∪ B ↔ σ z = 0 := by
      rw [hunion, mem_ssepOccupiedSites]
    rcases Fin.exists_fin_two.mp ⟨σ z, rfl⟩ with h | h
    · have hm : z ∈ ssepOccupiedSites τ ∪ B := hmem_iff.mpr h
      simp [hm, h]
    · have hm : z ∉ ssepOccupiedSites τ ∪ B := fun hm ↦ by
        rw [hmem_iff.mp hm] at h; exact absurd h (by decide)
      simp [hm, h]
  · rintro ⟨⟨b, hb⟩, q⟩ hp
    simp only [mem_sigma, mem_univ, mem_filter, true_and] at hp
    set σ : ChainConfig L 2 := fun z ↦ if z ∈ ssepOccupiedSites τ ∪ univ.image q then 0 else 1
    have hocc_σ : ssepOccupiedSites σ = ssepOccupiedSites τ ∪ univ.image q := by
      ext z; simp only [mem_ssepOccupiedSites, mem_union, mem_image, mem_univ, true_and, σ]
      split_ifs with h <;> simp [h]
    have hdisj : Disjoint (ssepOccupiedSites τ) (univ.image q) := by
      rw [disjoint_left]; intro z hz1 hz2
      obtain ⟨k, _, rfl⟩ := mem_image.mp hz2
      rw [mem_ssepOccupiedSites, hp.2 k] at hz1; exact absurd hz1 (by decide)
    have hsdiff : ssepOccupiedSites σ \ ssepOccupiedSites τ = univ.image q := by
      rw [hocc_σ]; exact union_sdiff_cancel_left hdisj
    have hcard : (ssepOccupiedSites σ \ ssepOccupiedSites τ).card = b := by
      rw [hsdiff, card_image_of_injective _ hp.1.injective, card_univ, Fintype.card_fin]
    clear_value σ
    subst hcard
    refine Sigma.ext rfl (heq_of_eq ?_)
    refine strictMono_fin_eq_of_range_eq
      ((ssepOccupiedSites σ \ ssepOccupiedSites τ).orderEmbOfFin rfl).strictMono hp.1 ?_
    ext z; rw [← hsdiff]; simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨k, rfl⟩; exact orderEmbOfFin_mem _ rfl k
    · intro hz
      have hmem : z ∈ Set.range
          ((ssepOccupiedSites σ \ ssepOccupiedSites τ).orderEmbOfFin rfl) := by
        rw [range_orderEmbOfFin]; exact hz
      obtain ⟨k, rfl⟩ := hmem; exact ⟨k, rfl⟩
  · intro σ hσ
    simp only [mem_filter, mem_univ, true_and] at hσ
    set B := ssepOccupiedSites σ \ ssepOccupiedSites τ
    have hrange : univ.image (B.orderEmbOfFin rfl) = B := by
      ext z; simp only [mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨k, rfl⟩; exact orderEmbOfFin_mem B rfl k
      · intro hz; have hmem : z ∈ Set.range (B.orderEmbOfFin rfl) := by
          rw [range_orderEmbOfFin]; exact hz
        obtain ⟨k, rfl⟩ := hmem; exact ⟨k, rfl⟩
    rw [hS1Inv_sub σ hσ, chainPsiPrime_ssep_eq_ssepSubsetSum, hrange, union_sdiff_of_subset hσ]

/-- Literal formula for $\Psi(\boldsymbol{\tau})$ at $N = 2$ as printed in `arXiv:2312.15532v1`,
with exponent $\beta_1^{L - s}$ and inner summation index $1 \le \ell_1 < \dots < \ell_s \le
|\boldsymbol{\tau}|$. -/
noncomputable def ssepPsiPaperFormula {L : ℕ} (α β : Fin 2 → ℝ) (τ : ChainConfig L 2) : ℝ :=
  ∑ b : Fin (L + 1),
    (-1 : ℝ) ^ b.1 *
      ∑ q ∈ univ.filter (fun q : Fin b.1 → Fin L ↦ StrictMono q),
        (∏ k : Fin b.1, if τ (q k) = 1 then (1 : ℝ) else 0) *
          ∑ s : Fin ((ssepOccupiedSites τ).card + b.1 + 1),
            (α 0 - β 0) ^ s.1 * (β 0) ^ (L - s.1) *
              ∑ ℓ ∈ univ.filter
                  (fun ℓ : Fin s.1 → Fin (ssepOccupiedSites τ).card ↦ StrictMono ℓ),
                ssepSubsetProduct L ((ssepOccupiedSites τ).orderEmbOfFin rfl) ℓ

theorem ssepPsiPaperFormula_def {L : ℕ} (α β : Fin 2 → ℝ) (τ : ChainConfig L 2) :
    ssepPsiPaperFormula α β τ =
      ∑ b : Fin (L + 1),
        (-1 : ℝ) ^ b.1 *
          ∑ q ∈ univ.filter (fun q : Fin b.1 → Fin L ↦ StrictMono q),
            (∏ k : Fin b.1, if τ (q k) = 1 then (1 : ℝ) else 0) *
              ∑ s : Fin ((ssepOccupiedSites τ).card + b.1 + 1),
                (α 0 - β 0) ^ s.1 * (β 0) ^ (L - s.1) *
                  ∑ ℓ ∈ univ.filter
                      (fun ℓ : Fin s.1 → Fin (ssepOccupiedSites τ).card ↦ StrictMono ℓ),
                    ssepSubsetProduct L ((ssepOccupiedSites τ).orderEmbOfFin rfl) ℓ := by rfl

/-- Counterexample showing that the literal printed formula `ssepPsiPaperFormula` disagrees with
`chainPsi` even for strictly positive normalized SSEP rates ($L = 2$, $\alpha = (2/3, 1/3)$,
$\beta = (1/3, 2/3)$, $\boldsymbol{\tau} = (1, 1)$). -/
theorem not_chainPsi_eq_ssepPsiPaperFormula :
    ∃ (L : ℕ) (α β : Fin 2 → ℝ) (τ : ChainConfig L 2),
      (∀ A : Fin 2, 0 < α A) ∧ (∀ A : Fin 2, 0 < β A) ∧
      (∑ A : Fin 2, α A = 1) ∧ (∑ A : Fin 2, β A = 1) ∧
      chainPsi α β τ ≠ ssepPsiPaperFormula α β τ := by
  refine ⟨2, ![2 / 3, 1 / 3], ![1 / 3, 2 / 3], fun _ ↦ 1, ?_, ?_, ?_, ?_, ?_⟩
  · intro A; fin_cases A <;> norm_num
  · intro A; fin_cases A <;> norm_num
  · rw [Fin.sum_univ_two]; norm_num
  · rw [Fin.sum_univ_two]; norm_num
  · set α : Fin 2 → ℝ := ![2 / 3, 1 / 3]
    set β : Fin 2 → ℝ := ![1 / 3, 2 / 3]
    set τ : ChainConfig 2 2 := fun _ ↦ 1
    have hocc : ssepOccupiedSites τ = ∅ := by ext z; simp [ssepOccupiedSites, τ]
    have hcard : (ssepOccupiedSites τ).card = 0 := by rw [hocc, card_empty]
    have hpaper : ssepPsiPaperFormula α β τ = 0 := by
      rw [ssepPsiPaperFormula_def]
      have htau1 : ∀ x : Fin 2, τ x = 1 := fun _ ↦ rfl
      simp only [htau1, ↓reduceIte, prod_const_one, one_mul, sum_const, nsmul_eq_mul]
      have hinner : ∀ b : Fin 3,
          (∑ s : Fin ((ssepOccupiedSites τ).card + b.1 + 1),
            (α 0 - β 0) ^ s.1 * (β 0) ^ (2 - s.1) *
              ∑ ℓ ∈ univ.filter
                  (fun ℓ : Fin s.1 → Fin (ssepOccupiedSites τ).card ↦ StrictMono ℓ),
                ssepSubsetProduct 2 ((ssepOccupiedSites τ).orderEmbOfFin rfl) ℓ) = 1 / 9 := by
        intro b
        have h0 : (univ.filter fun ℓ : Fin 0 → Fin (ssepOccupiedSites τ).card ↦ StrictMono ℓ) =
            {Fin.elim0} := by
          ext ℓ; simp only [mem_filter, mem_univ, true_and, mem_singleton]
          exact ⟨fun _ ↦ funext fun x ↦ Fin.elim0 x, fun _ x ↦ Fin.elim0 x⟩
        have hpos : ∀ s : Fin ((ssepOccupiedSites τ).card + b.1 + 1), s ≠ ⟨0, by omega⟩ →
            (univ.filter fun ℓ : Fin s.1 → Fin (ssepOccupiedSites τ).card ↦ StrictMono ℓ) = ∅ := by
          intro s hs; ext ℓ; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
          have hspos : 0 < s.1 := Nat.pos_of_ne_zero fun h0' ↦ hs (Fin.ext h0')
          have hempty : IsEmpty (Fin (ssepOccupiedSites τ).card) := by
            rw [hcard]; exact Fin.isEmpty
          exact fun _ ↦ hempty.false (ℓ ⟨0, hspos⟩)
        rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · dsimp only; rw [h0]; simp [β]; norm_num
        · intro s _ hs; rw [hpos s hs, sum_empty, mul_zero]
        · intro hmem; exact absurd (mem_univ _) hmem
      have hc0 : (univ.filter fun q : Fin 0 → Fin 2 ↦ StrictMono q).card = 1 := by
        have h : (univ.filter fun q : Fin 0 → Fin 2 ↦ StrictMono q) = {Fin.elim0} := by
          ext q; simp only [mem_filter, mem_univ, true_and, mem_singleton]
          exact ⟨fun _ ↦ funext fun x ↦ Fin.elim0 x, fun _ x ↦ Fin.elim0 x⟩
        rw [h, card_singleton]
      have hc1 : (univ.filter fun q : Fin 1 → Fin 2 ↦ StrictMono q).card = 2 := by
        have h : (univ.filter fun q : Fin 1 → Fin 2 ↦ StrictMono q) = univ := by
          ext q; simp only [mem_filter, mem_univ, true_and, iff_true]
          intro a b hab; fin_cases a; fin_cases b; exact absurd hab (lt_irrefl _)
        rw [h, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; norm_num
      have hc2 : (univ.filter fun q : Fin 2 → Fin 2 ↦ StrictMono q).card = 1 := by
        have h : (univ.filter fun q : Fin 2 → Fin 2 ↦ StrictMono q) = {id} := by
          ext q; simp only [mem_filter, mem_univ, true_and, mem_singleton]
          refine ⟨fun hq ↦ ?_, fun h ↦ h ▸ strictMono_id⟩
          have hlt : (q 0).1 < (q 1).1 := hq (by decide : (0 : Fin 2) < 1)
          have h0 := (q 0).2; have h1 := (q 1).2
          ext i; fin_cases i <;> simp <;> omega
        rw [h, card_singleton]
      have h0' := hinner 0; have h1' := hinner 1; have h2' := hinner 2
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h0' h1' h2'
      rw [Fin.sum_univ_three]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
      rw [hc0, hc1, hc2, h0', h1', h2']
      norm_num
    have hactual : chainPsi α β τ = 13 / 54 := by
      rw [chainPsi_eq_chainS1Inv_mulVec_chainPsiPrime, mulVec, dotProduct]
      let e : (Fin 2 × Fin 2) ≃ ChainConfig 2 2 := (finTwoArrowEquiv (Fin 2)).symm
      have hterm : ∀ a b : Fin 2,
          chainS1Inv 2 2 τ (e (a, b)) * chainPsiPrime α β (e (a, b)) =
            (if a = 0 then -1 else 1) * (if b = 0 then -1 else 1) *
              chainPsiPrime α β (e (a, b)) := by
        intro a b; congr 1
        rw [chainS1Inv_apply, Fin.prod_univ_two]
        fin_cases a <;> fin_cases b <;> simp [e, τ, holeIdx_two, speciesIdx_two]
      rw [← e.sum_comp, Fintype.sum_prod_type]
      simp_rw [hterm, chainPsiPrime_ssep_eq_ssepSubsetSum, Fin.sum_univ_two]
      have hs11 : ssepOccupiedSites (e (1, 1)) = ∅ := by
        ext z; fin_cases z <;> simp [ssepOccupiedSites, e]
      have hs01 : ssepOccupiedSites (e (0, 1)) = {0} := by
        ext z; fin_cases z <;> simp [ssepOccupiedSites, e]
      have hs10 : ssepOccupiedSites (e (1, 0)) = {1} := by
        ext z; fin_cases z <;> simp [ssepOccupiedSites, e]
      have hs00 : ssepOccupiedSites (e (0, 0)) = univ := by
        ext z; fin_cases z <;> simp [ssepOccupiedSites, e]
      rw [hs11, hs01, hs10, hs00, ssepSubsetSum_empty, ssepSubsetSum_singleton,
        ssepSubsetSum_singleton, ssepSubsetSum_univ_two]
      simp [α, β]; norm_num
    rw [hpaper, hactual]; norm_num

end Papers.arxiv_2312_15532
