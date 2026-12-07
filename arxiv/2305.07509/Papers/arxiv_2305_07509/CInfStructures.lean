module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. J. Pan-Collantes, C. Muriel, A. Ruiz, J.
   L. Romero, "$\mathcal{C}^{\infty}$-structures in the integration of involutive
   distributions", arXiv:2305.07509, https://arxiv.org/abs/2305.07509, DOI:
   https://doi.org/10.1088/1402-4896/ace403. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_07509.DistributionsAndSymmetries
public import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth

/-!
# $\mathcal{C}^{\infty}$-Structures, $\mathcal{Z}$-Relatedness, and Pullback Reduction

This module formalizes Section 3 of Pan-Collantes, Muriel, Ruiz, and Romero (`arXiv:2305.07509v1`):

1. **Primal and dual $\mathcal{C}^{\infty}$-structures (Section 3.1)**:
   - `Papers.arxiv_2305_07509.partialFrame` and `Papers.arxiv_2305_07509.IsCInfStructure`:
     ordered chains $\langle X_1, \ldots, X_{n-r} \rangle$ where each $X_k$ is a
     $\mathcal{C}^{\infty}$-symmetry of $\mathcal{S}(\mathcal{X}_{k-1})$ (Definition 3.1).
   - `Papers.arxiv_2305_07509.IsSolvableStructure` and
     `Papers.arxiv_2305_07509.IsCInfStructure.replace_smul`: solvable structures and
     invariance under rescaling any member by a nowhere-vanishing smooth function (Remark 3.1).
   - `Papers.arxiv_2305_07509.tailForms`,
     `Papers.arxiv_2305_07509.IsDifferentiallyClosedPfaffian`, and
     `Papers.arxiv_2305_07509.IsCInfStructureOfForms`: dual $\mathcal{C}^{\infty}$-structures
     of 1-forms $\langle \omega_1, \ldots, \omega_{n-r} \rangle$ (Definition 3.2).
   - `Papers.arxiv_2305_07509.AreZRelated`,
     `Papers.arxiv_2305_07509.AreZRelated.contract_diag_ne_zero`, and
     `Papers.arxiv_2305_07509.AreZRelated.replace_smul`: $\mathcal{Z}$-relatedness and
     non-vanishing diagonal pairings $X_i \lrcorner \omega_i \neq 0$.

2. **Volume-form construction and dual $\mathcal{Z}$-relatedness (Section 3.2)**:
   - `Papers.arxiv_2305_07509.frameDet` and `Papers.arxiv_2305_07509.frameDet_ne_zero`: the
     frame determinant $\Delta$.
   - `Papers.arxiv_2305_07509.contractedOneForm`, `Papers.arxiv_2305_07509.normalizedOneForm`,
     and `Papers.arxiv_2305_07509.AreDuallyZRelated`: contraction construction of $\omega_i$
     and normalized 1-forms $\sigma_i$ satisfying $X_i \lrcorner \sigma_j = \delta_{ij}$.

3. **Stepwise Pfaffian integration and pullback reduction (Section 3.3)**:
   - `Papers.arxiv_2305_07509.isFrobeniusIntegrableOneForm_last` and
     `Papers.arxiv_2305_07509.pullback_isCInfStructureOfForms`: Frobenius integrability of the
     last 1-form, first-integral property along $\mathcal{Z}$, and reduction of a
     $\mathcal{C}^{\infty}$-structure of 1-forms to a level set via pullback.
   - `Papers.arxiv_2305_07509.corankOne_cInfStructureOfForms_frobeniusIntegrable`: corank-1 base
     case (Remark 3.3).

## Source correspondence

- `01_estilo_Arxiv_original.tex` (`arXiv:2305.07509v1`):
  - Section 3.1, Definition 3.1: `partialFrame`, `IsCInfStructure`.
  - Remark 3.1: `IsSolvableStructure`, `IsSolvableStructure.isCInfStructure`,
    `IsCInfStructure.replace_smul`.
  - Definition 3.2: `tailForms`, `IsDifferentiallyClosedPfaffian`,
    `IsCInfStructureOfForms`.
  - Eqs. (14)–(15): `AreZRelated`,
    `AreZRelated.contract_diag_ne_zero`, `AreZRelated.replace_smul`.
  - Section 3.2, Eqs. (16)–(19): `frameDet`, `frameDet_ne_zero`,
    `contractedOneForm`, `normalizedOneForm`, `AreDuallyZRelated`, `normalizedOneForm_duality`
    (with `normalizedOneForm_areDuallyZRelated` proved in `CInfStructuresDuality.lean`).
  - Section 3.3 & Remark 3.3:
    `isFrobeniusIntegrableOneForm_of_isDifferentiallyClosedPfaffian_one`,
    `isFrobeniusIntegrableOneForm_last`, `pullback_isCInfStructureOfForms`,
    `corankOne_cInfStructureOfForms_frobeniusIntegrable`.

## Formalization Notes

None in this section.
-/

public section

open Bundle Filter Manifold VectorField TauCeti
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2305_07509

section Section3_1

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem spanDistribution_le_of_forall_mem {r s : ℕ}
    {A : Fin r → SmoothVF I M} {B : Fin s → SmoothVF I M} {x : M}
    (h : ∀ i : Fin r, A i x ∈ spanDistribution B x) :
    spanDistribution A x ≤ spanDistribution B x := by
  intro v hv
  obtain ⟨c, rfl⟩ := (mem_spanDistribution_iff A x v).mp hv
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (h i)

/-- The partial frame $\mathcal{X}_k := \{Z_1,\ldots,Z_r,X_1,\ldots,X_k\}$ formed by
concatenating `Z` with the first `k.1` vector fields of `X`. -/
@[expose] def partialFrame {r m : ℕ} (Z : Fin r → SmoothVF I M) (X : Fin m → SmoothVF I M)
    (k : Fin (m + 1)) : Fin (r + k.1) → SmoothVF I M :=
  Fin.append Z (fun j : Fin k.1 ↦ X ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_lt_succ k.2)⟩)

/-- At `k = 0`, `partialFrame Z X 0` consists solely of `Z`. -/
@[simp]
theorem partialFrame_zero {r m : ℕ} (Z : Fin r → SmoothVF I M) (X : Fin m → SmoothVF I M) :
    partialFrame Z X 0 = Fin.append Z Fin.elim0 := by
  ext i
  refine Fin.addCases (fun a ↦ ?_) (fun b ↦ Fin.elim0 b) i
  change (Fin.append Z (fun j : Fin (0 : Fin (m + 1)).1 ↦
      X ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_lt_succ (0 : Fin (m + 1)).2)⟩)
    (Fin.castAdd (0 : Fin (m + 1)).1 a)) _ =
    (Fin.append Z Fin.elim0 (Fin.castAdd 0 a)) _
  rw [Fin.append_left, Fin.append_left]

/-- Evaluating `partialFrame Z X k` on the left block `Fin.castAdd k.1 a` returns `Z a`. -/
theorem partialFrame_castAdd {r m : ℕ} (Z : Fin r → SmoothVF I M) (X : Fin m → SmoothVF I M)
    (k : Fin (m + 1)) (a : Fin r) :
    partialFrame Z X k (Fin.castAdd k.1 a) = Z a := by
  simp [partialFrame, Fin.append_left]

/-- Evaluating `partialFrame Z X k` on the right block `Fin.natAdd r b` returns `X b`. -/
theorem partialFrame_natAdd {r m : ℕ} (Z : Fin r → SmoothVF I M) (X : Fin m → SmoothVF I M)
    (k : Fin (m + 1)) (b : Fin k.1) :
    partialFrame Z X k (Fin.natAdd r b) =
      X ⟨b.1, lt_of_lt_of_le b.2 (Nat.le_of_lt_succ k.2)⟩ := by
  simp [partialFrame, Fin.append_right]

/-- Pointwise relation between `partialFrame Z X k.succ` and appending `X k` to
`partialFrame Z X k.castSucc`. -/
theorem partialFrame_succ_apply {r m : ℕ} (Z : Fin r → SmoothVF I M) (X : Fin m → SmoothVF I M)
    (k : Fin m) (i : Fin (r + k.1 + 1)) :
    partialFrame Z X k.succ (i.cast (Nat.add_assoc r k.1 1)) =
      (Fin.snoc (partialFrame Z X k.castSucc) (X k) :
        Fin (r + k.1 + 1) → SmoothVF I M) i := by
  refine Fin.lastCases ?_ ?_ i
  · have hcast : (Fin.last (r + k.1)).cast (Nat.add_assoc r k.1 1) =
        Fin.natAdd r (Fin.last k.1) := Fin.ext (by simp)
    rw [hcast, partialFrame, Fin.append_right, Fin.snoc_last]
    rfl
  · intro j
    rw [Fin.snoc_castSucc]
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) j
    · have hcast : (Fin.castAdd k.1 a).castSucc.cast (Nat.add_assoc r k.1 1) =
          Fin.castAdd (k.1 + 1) a := Fin.ext (by simp)
      rw [hcast]
      simp [partialFrame, Fin.append_left]
    · have hcast : (Fin.natAdd r b).castSucc.cast (Nat.add_assoc r k.1 1) =
          Fin.natAdd r b.castSucc := Fin.ext (by simp)
      rw [hcast]
      simp only [partialFrame, Fin.append_right]
      rfl

/-- Appending `X k` to `partialFrame Z X k.castSucc` yields `partialFrame Z X k.succ` up to
associativity of addition. -/
theorem partialFrame_succ {r m : ℕ} (Z : Fin r → SmoothVF I M) (X : Fin m → SmoothVF I M)
    (k : Fin m) :
    (fun i : Fin (r + k.1 + 1) ↦ partialFrame Z X k.succ (i.cast (Nat.add_assoc r k.1 1))) =
      Fin.snoc (partialFrame Z X k.castSucc) (X k) :=
  funext (partialFrame_succ_apply Z X k)

/-- The distribution spanned by `partialFrame Z X 0` equals `spanDistribution Z`. -/
theorem spanDistribution_partialFrame_zero {r m : ℕ} (Z : Fin r → SmoothVF I M)
    (X : Fin m → SmoothVF I M) (x : M) :
    spanDistribution (partialFrame Z X 0) x = spanDistribution Z x := by
  apply le_antisymm
  · refine spanDistribution_le_of_forall_mem fun i ↦ ?_
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ Fin.elim0 b) i
    have h : partialFrame Z X 0 (Fin.castAdd (0 : Fin (m + 1)).1 a) = Z a := by
      rw [partialFrame, Fin.append_left]
    rw [h]
    exact generator_mem_spanDistribution Z a x
  · refine spanDistribution_le_of_forall_mem fun a ↦ ?_
    have h : partialFrame Z X 0 (Fin.castAdd (0 : Fin (m + 1)).1 a) x = Z a x := by
      rw [partialFrame, Fin.append_left]
    rw [← h]
    exact generator_mem_spanDistribution (partialFrame Z X 0)
      (Fin.castAdd (0 : Fin (m + 1)).1 a) x

/-- Definition 3.1: an ordered tuple $\langle X_1,\ldots,X_{n-r}\rangle$ is a
$\mathcal{C}^{\infty}$-structure for $\mathcal{Z} = \mathcal{S}(\{Z_1,\ldots,Z_r\})$ if each $X_k$
is a $\mathcal{C}^{\infty}$-symmetry of $\mathcal{S}(\mathcal{X}_{k-1})$. -/
@[expose] def IsCInfStructure {r m : ℕ} (Z : Fin r → SmoothVF I M) (X : Fin m → SmoothVF I M) :
    Prop :=
  ∀ k : Fin m, IsCInfSymmetry (partialFrame Z X k.castSucc) (X k)

/-- Remark 3.1 (1): a solvable structure is an ordered tuple $\langle Y_1,\ldots,Y_{n-r}\rangle$
where each $Y_k$ is pointwise linearly independent of $\mathcal{X}_{k-1}$, is a symmetry of
$\mathcal{S}(\mathcal{X}_{k-1})$, and has smooth bracket coordinates. -/
@[expose] def IsSolvableStructure {r m : ℕ} (Z : Fin r → SmoothVF I M) (Y : Fin m → SmoothVF I M) :
    Prop :=
  ∀ k : Fin m,
    (∀ x : M, LinearIndependent ℝ
      (Fin.snoc (fun i : Fin (r + k.1) ↦ partialFrame Z Y k.castSucc i x) (Y k x))) ∧
    IsDistributionSymmetry (partialFrame Z Y k.castSucc) (Y k) ∧
    ∀ j : Fin (r + k.1), ∃ c : Fin (r + k.1) → C^∞⟮I, M; ℝ⟯,
      ∀ x : M, mlieBracket I (Y k) (partialFrame Z Y k.castSucc j) x =
        ∑ l : Fin (r + k.1), c l x • partialFrame Z Y k.castSucc l x

/-- Remark 3.1 (1): every solvable structure is a $\mathcal{C}^{\infty}$-structure. -/
theorem IsSolvableStructure.isCInfStructure {r m : ℕ} {Z : Fin r → SmoothVF I M}
    {Y : Fin m → SmoothVF I M} (hY : IsSolvableStructure Z Y) :
    IsCInfStructure Z Y := fun k ↦
  let ⟨hind, _, hcoord⟩ := hY k
  ⟨hind, fun j ↦ let ⟨c, hc⟩ := hcoord j; ⟨0, c, fun x ↦ by simp [hc x]⟩⟩

/-- Helper for Remark 3.1 (2): rescaling one frame generator of a distribution by a
nowhere-vanishing smooth function preserves $\mathcal{C}^{\infty}$-symmetries. -/
private theorem IsCInfSymmetry.replace_smul [FiniteDimensional ℝ E] {s : ℕ}
    {P : Fin s → SmoothVF I M} {W : SmoothVF I M} (hW : IsCInfSymmetry P W)
    (idx : Fin s) {h : C^∞⟮I, M; ℝ⟯} (hh : ∀ x : M, h x ≠ 0) :
    IsCInfSymmetry (Function.update P idx (h • P idx)) W := by
  refine And.intro (fun x ↦ ?_) (fun a ↦ ?_)
  · have hli := hW.1 x
    rw [Fintype.linearIndependent_iff] at hli ⊢
    intro coeff hsum
    rw [Fin.sum_univ_castSucc, Fin.snoc_last] at hsum
    let coeff' : Fin (s + 1) → ℝ :=
      Fin.snoc (fun j : Fin s ↦ if j = idx then coeff j.castSucc * h x else coeff j.castSucc)
        (coeff (Fin.last s))
    let vfam : Fin (s + 1) → TangentSpace I x :=
      Fin.snoc (fun j : Fin s ↦ P j x) (W x)
    have hsum' : ∑ j : Fin (s + 1), coeff' j • vfam j = 0 := by
      rw [Fin.sum_univ_castSucc]
      have hterm : ∑ j : Fin s,
          (if j = idx then coeff j.castSucc * h x else coeff j.castSucc) • P j x =
          ∑ j : Fin s, coeff j.castSucc • (Function.update P idx (h • P idx) j) x := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : j = idx
        · subst hj
          simp [Function.update_self, mul_smul]
        · simp [hj]
      simp only [coeff', vfam, Fin.snoc_castSucc, Fin.snoc_last]
      rw [hterm]
      simp only [Fin.snoc_castSucc] at hsum
      exact hsum
    have hzero := hli coeff' hsum'
    intro j
    refine Fin.lastCases ?_ ?_ j
    · simpa [coeff'] using hzero (Fin.last s)
    · intro b
      have hb := hzero b.castSucc
      simp only [coeff', Fin.snoc_castSucc] at hb
      by_cases hbi : b = idx
      · subst hbi
        simp only [↓reduceIte, mul_eq_zero] at hb
        exact hb.resolve_right (hh x)
      · simpa [hbi] using hb
  · let hinv : C^∞⟮I, M; ℝ⟯ := ⟨fun x ↦ (h x)⁻¹, h.contMDiff.inv₀ hh⟩
    by_cases ha : a = idx
    · subst ha
      obtain ⟨lam, c, hbr⟩ := hW.2 a
      let lam' : C^∞⟮I, M; ℝ⟯ := h * lam
      let c' : Fin s → C^∞⟮I, M; ℝ⟯ := fun l ↦
        if l = a then (vfDeriv W h + h * c a) * hinv else h * c l
      refine ⟨lam', c', fun x ↦ ?_⟩
      have hP'a : Function.update P a (h • P a) a = h • P a := Function.update_self a (h • P a) P
      rw [hP'a, mlieBracket_swap (V := ⇑W) (W := ⇑(h • P a)), Pi.neg_apply,
        mlieBracket_smul_left_apply, neg_add, mlieBracket_swap (V := ⇑(P a)) (W := ⇑W),
        Pi.neg_apply, smul_neg, neg_neg, hbr x]
      have hPa_eq : P a x = (h x)⁻¹ • (Function.update P a (h • P a) a) x := by
        rw [hP'a, smul_vf_apply, smul_smul, inv_mul_cancel₀ (hh x), one_smul]
      have hsum_eq : ∑ l : Fin s, (h x * c l x) • P l x =
          (h x * c a x * (h x)⁻¹) • (Function.update P a (h • P a) a) x +
            ∑ l ∈ Finset.univ.erase a,
              (h x * c l x) • (Function.update P a (h • P a) l) x := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
        congr 1
        · rw [hPa_eq, smul_smul]
        · refine Finset.sum_congr rfl fun l hl ↦ ?_
          have hla : l ≠ a := (Finset.mem_erase.mp hl).1
          simp [hla]
      have hrhs : ∑ l : Fin s, c' l x • (Function.update P a (h • P a) l) x =
          ((vfDeriv W h x + h x * c a x) * (h x)⁻¹) • (Function.update P a (h • P a) a) x +
            ∑ l ∈ Finset.univ.erase a,
              (h x * c l x) • (Function.update P a (h • P a) l) x := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
        congr 1
        · simp [c']
          rfl
        · refine Finset.sum_congr rfl fun l hl ↦ ?_
          have hla : l ≠ a := (Finset.mem_erase.mp hl).1
          simp [c', hla]
      rw [hrhs, smul_add, Finset.smul_sum]
      have hsum_push : ∑ l : Fin s, h x • (c l x • P l x) =
          ∑ l : Fin s, (h x * c l x) • P l x :=
        Finset.sum_congr rfl fun l _ ↦ by rw [mul_smul]
      rw [hsum_push, hsum_eq, hPa_eq]
      have hlam_term : h x • (lam x • W x) = lam' x • W x := by
        change h x • (lam x • W x) = (h x * lam x) • W x
        rw [mul_smul]
      rw [neg_smul, neg_neg, hlam_term, add_mul, add_smul, smul_smul]
      module
    · obtain ⟨lam, c, hbr⟩ := hW.2 a
      let c' : Fin s → C^∞⟮I, M; ℝ⟯ := fun l ↦ if l = idx then c idx * hinv else c l
      refine ⟨lam, c', fun x ↦ ?_⟩
      have hP'a : Function.update P idx (h • P idx) a = P a :=
        Function.update_of_ne ha (h • P idx) P
      rw [hP'a, hbr x]
      congr 1
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      by_cases hl : l = idx
      · subst hl
        have hP'l : Function.update P l (h • P l) l = h • P l :=
          Function.update_self l (h • P l) P
        have hhinv : (c l * hinv) x = c l x * (h x)⁻¹ := rfl
        simp only [c', ↓reduceIte, hhinv, hP'l, smul_vf_apply, smul_smul]
        rw [mul_assoc, inv_mul_cancel₀ (hh x), mul_one]
      · simp [c', hl]

/-- Remark 3.1 (2): replacing any element $X_i$ of a $\mathcal{C}^{\infty}$-structure by $h X_i$
for a nowhere-vanishing smooth function $h$ yields another $\mathcal{C}^{\infty}$-structure. -/
theorem IsCInfStructure.replace_smul [FiniteDimensional ℝ E] {r m : ℕ}
    {Z : Fin r → SmoothVF I M} {X : Fin m → SmoothVF I M} (hX : IsCInfStructure Z X)
    (i : Fin m) {h : C^∞⟮I, M; ℝ⟯} (hh : ∀ x : M, h x ≠ 0) :
    IsCInfStructure Z (Function.update X i (h • X i)) := by
  let X' := Function.update X i (h • X i)
  intro k
  change IsCInfSymmetry (partialFrame Z X' k.castSucc) (X' k)
  rcases lt_trichotomy k.1 i.1 with hlt | heq | hgt
  · have hXk : X' k = X k := Function.update_of_ne (Fin.ne_of_val_ne (Nat.ne_of_lt hlt)) _ _
    have hPf : partialFrame Z X' k.castSucc = partialFrame Z X k.castSucc := by
      ext a
      refine Fin.addCases (fun b ↦ ?_) (fun b ↦ ?_) a
      · simp [partialFrame]
      · have hb : b.1 < k.1 := b.2
        let idx_b : Fin m := ⟨b.1, lt_of_lt_of_le b.2 (Nat.le_of_lt_succ k.castSucc.2)⟩
        have hne_bi : idx_b ≠ i := Fin.ne_of_val_ne (by dsimp [idx_b]; omega)
        simp only [partialFrame, Fin.append_right, X']
        rw [Function.update_of_ne hne_bi]
    rw [hXk, hPf]
    exact hX k
  · have hki : k = i := Fin.ext heq
    subst hki
    have hXk : X' k = h • X k := Function.update_self k _ _
    have hPf : partialFrame Z X' k.castSucc = partialFrame Z X k.castSucc := by
      ext a
      refine Fin.addCases (fun b ↦ ?_) (fun b ↦ ?_) a
      · simp [partialFrame]
      · have hb : b.1 < k.1 := b.2
        let idx_b : Fin m := ⟨b.1, lt_of_lt_of_le b.2 (Nat.le_of_lt_succ k.castSucc.2)⟩
        have hne_bk : idx_b ≠ k := Fin.ne_of_val_ne (by dsimp [idx_b]; omega)
        simp only [partialFrame, Fin.append_right, X']
        rw [Function.update_of_ne hne_bk]
    rw [hXk, hPf]
    exact (hX k).smul hh
  · have hXk : X' k = X k := Function.update_of_ne (Fin.ne_of_val_ne (Nat.ne_of_gt hgt)) _ _
    let idx : Fin (r + k.1) := Fin.natAdd r ⟨i.1, hgt⟩
    have hPf : partialFrame Z X' k.castSucc =
        Function.update (partialFrame Z X k.castSucc) idx
          (h • partialFrame Z X k.castSucc idx) := by
      ext a
      refine Fin.addCases (fun b ↦ ?_) (fun b ↦ ?_) a
      · have hne : Fin.castAdd k.1 b ≠ idx := by
          intro h0
          have := congrArg Fin.val h0
          simp only [idx, Fin.val_castAdd, Fin.val_natAdd] at this
          omega
        simp [partialFrame, Function.update_of_ne hne]
      · by_cases hbi : b.1 = i.1
        · have hb_eq : Fin.natAdd r b = idx := Fin.ext (by simp [idx, hbi])
          have hsub : (⟨b.1, lt_of_lt_of_le b.2 (Nat.le_of_lt_succ k.castSucc.2)⟩ : Fin m) = i :=
            Fin.ext hbi
          rw [hb_eq, Function.update_self]
          have hval : partialFrame Z X' k.castSucc idx = h • partialFrame Z X k.castSucc idx := by
            ext y
            have hb_idx : idx = Fin.natAdd r b := hb_eq.symm
            rw [hb_idx]
            simp [partialFrame, Fin.append_right, X', hsub]
          rw [hval]
        · have hne : Fin.natAdd r b ≠ idx := by
            intro h0
            have := congrArg Fin.val h0
            simp only [idx, Fin.val_natAdd] at this
            exact hbi (Nat.add_left_cancel this)
          rw [Function.update_of_ne hne]
          let idx_b : Fin m := ⟨b.1, lt_of_lt_of_le b.2 (Nat.le_of_lt_succ k.castSucc.2)⟩
          have hne_bi : idx_b ≠ i := Fin.ne_of_val_ne (by dsimp [idx_b]; exact hbi)
          simp only [partialFrame, Fin.append_right, X']
          rw [Function.update_of_ne hne_bi]
    rw [hXk, hPf]
    exact (hX k).replace_smul idx hh

/-- The tail collection $\Lambda_k := \{\omega_{k+1},\ldots,\omega_{n-r}\}$ (with $\Lambda_{n-r} =
\emptyset$). -/
@[expose] def tailForms {m : ℕ} (eta : Fin m → SmoothForm I M ℝ 1) (k : Fin (m + 1)) :
    Fin (m - k.1) → SmoothForm I M ℝ 1 :=
  fun j : Fin (m - k.1) ↦ eta ⟨k.1 + j.1, by omega⟩

/-- Pointwise indexing of `tailForms eta k`. -/
theorem tailForms_eval {m : ℕ} (eta : Fin m → SmoothForm I M ℝ 1) (k : Fin (m + 1))
    (j : Fin (m - k.1)) :
    tailForms eta k j = eta ⟨k.1 + j.1, by omega⟩ :=
  rfl

/-- Differential closure of a Pfaffian system: each $dS_i$ lies in the algebraic exterior ideal
generated by $S$, i.e. $dS_i = \sum_j \theta_{ij} \wedge S_j$. -/
@[expose] def IsDifferentiallyClosedPfaffian {s : ℕ} (S : Fin s → SmoothForm I M ℝ 1) : Prop :=
  ∀ i : Fin s, ∃ theta : Fin s → SmoothForm I M ℝ 1,
    ∀ x : M, mextDeriv (S i).1 x = ∑ j : Fin s, RoughForm.wedge (theta j).1 (S j).1 x

/-- Definition 3.2: an ordered tuple $\langle \omega_1,\ldots,
\omega_{n-r}\rangle$ of pointwise linearly independent 1-forms is a
$\mathcal{C}^{\infty}$-structure of 1-forms for $\mathcal{Z} = \mathcal{S}(\{Z_1,\ldots,Z_r\})$
if $\Lambda_0^\perp = \mathcal{Z}$ and each $\Lambda_k$ generates a differential ideal. -/
@[expose] def IsCInfStructureOfForms {r m : ℕ} (Z : Fin r → SmoothVF I M)
    (eta : Fin m → SmoothForm I M ℝ 1) : Prop :=
  (∀ x : M, LinearIndependent ℝ (fun i : Fin m ↦ (eta i).1 x)) ∧
  (∀ x : M, characteristicDistribution (tailForms eta 0) x = spanDistribution Z x) ∧
  (∀ k : Fin m, IsDifferentiallyClosedPfaffian (tailForms eta k.castSucc))

/-- Eqs. (14)–(15): $\langle X_1,\ldots,X_{n-r}\rangle$
and $\langle \omega_1,\ldots,\omega_{n-r}\rangle$ are $\mathcal{Z}$-related if they are primal and
dual $\mathcal{C}^{\infty}$-structures for $\mathcal{Z}$ satisfying
$\mathcal{S}(\Lambda_k)^\perp = \mathcal{S}(\mathcal{X}_k)$ for all $0 \le k \le n - r - 1$. -/
@[expose] def AreZRelated {r m : ℕ} (Z : Fin r → SmoothVF I M) (X : Fin m → SmoothVF I M)
    (eta : Fin m → SmoothForm I M ℝ 1) : Prop :=
  IsCInfStructure Z X ∧
  IsCInfStructureOfForms Z eta ∧
  ∀ k : Fin m, ∀ x : M,
    characteristicDistribution (tailForms eta k.castSucc) x =
      spanDistribution (partialFrame Z X k.castSucc) x

/-- Diagonal non-vanishing (`[Remark 3.4 (a)]`): if $\langle X_1,\ldots,X_{n-r}\rangle$ and
$\langle \omega_1,\ldots,\omega_{n-r}\rangle$ are $\mathcal{Z}$-related, then
$X_i \lrcorner \omega_i$ is nowhere-vanishing for every $i$. -/
theorem AreZRelated.contract_diag_ne_zero {r m : ℕ} {Z : Fin r → SmoothVF I M}
    {X : Fin m → SmoothVF I M} {eta : Fin m → SmoothForm I M ℝ 1}
    (hrel : AreZRelated Z X eta) (i : Fin m) (x : M) :
    contractOneForm (X i) (eta i) x ≠ 0 := by
  intro h0
  rw [contractOneForm_apply] at h0
  obtain ⟨hX, _, hdual⟩ := hrel
  have hi_lt : i.1 < m := i.2
  have hmem_char : X i x ∈ characteristicDistribution (tailForms eta i.castSucc) x := by
    rw [mem_characteristicDistribution_iff]
    intro j
    have hj_lt : j.1 < m - i.1 := by simp
    rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
    · have hidx : (⟨i.castSucc.1 + j.1, by simp; omega⟩ : Fin m) = i :=
        Fin.ext (by simp [hj0])
      simp only [tailForms, hidx]
      exact h0
    · let idx : Fin m := ⟨i.1 + j.1, by omega⟩
      have hXi_mem : X i x ∈ spanDistribution (partialFrame Z X idx.castSucc) x := by
        have hgen : partialFrame Z X idx.castSucc (Fin.natAdd r ⟨i.1, by dsimp [idx]; omega⟩) =
            X i := by
          simp only [partialFrame, Fin.append_right]
        rw [← hgen]
        exact generator_mem_spanDistribution (partialFrame Z X idx.castSucc)
          (Fin.natAdd r ⟨i.1, by dsimp [idx]; omega⟩) x
      rw [← hdual idx x, mem_characteristicDistribution_iff] at hXi_mem
      have h0j := hXi_mem ⟨0, by dsimp [idx]; simp; omega⟩
      have hidx0 : (⟨i.castSucc.1 + j.1, by simp; omega⟩ : Fin m) =
          ⟨idx.castSucc.1 + 0, by dsimp [idx]; omega⟩ :=
        Fin.ext (by simp only [idx, Fin.val_castSucc, add_zero])
      dsimp only [tailForms] at h0j ⊢
      rw [hidx0]
      exact h0j
  rw [hdual i x, mem_spanDistribution_iff] at hmem_char
  obtain ⟨c, hc⟩ := hmem_char
  obtain ⟨hli_all, _⟩ := hX i
  have hli := hli_all x
  rw [Fintype.linearIndependent_iff] at hli
  let coeff : Fin (r + i.1 + 1) → ℝ := Fin.snoc c (-1)
  let vfam : Fin (r + i.1 + 1) → TangentSpace I x :=
    Fin.snoc (fun b : Fin (r + i.1) ↦ partialFrame Z X i.castSucc b x) (X i x)
  have hsum : ∑ a : Fin (r + i.1 + 1), coeff a • vfam a = 0 := by
    rw [Fin.sum_univ_castSucc]
    simp only [coeff, vfam, Fin.snoc_castSucc, Fin.snoc_last, neg_one_smul]
    have hc' : ∑ b : Fin (r + i.1), c b • (partialFrame Z X i.castSucc b) x = (X i) x := hc
    rw [hc', add_neg_cancel]
  have hlast := hli coeff hsum (Fin.last (r + i.1))
  simp [coeff] at hlast

/-- Rescaling $X_i$ by a nowhere-vanishing smooth function preserves $\mathcal{Z}$-relatedness. -/
theorem AreZRelated.replace_smul [FiniteDimensional ℝ E] {r m : ℕ}
    {Z : Fin r → SmoothVF I M} {X : Fin m → SmoothVF I M}
    {eta : Fin m → SmoothForm I M ℝ 1} (hrel : AreZRelated Z X eta)
    (i : Fin m) {h : C^∞⟮I, M; ℝ⟯} (hh : ∀ x : M, h x ≠ 0) :
    AreZRelated Z (Function.update X i (h • X i)) eta := by
  let X' := Function.update X i (h • X i)
  refine ⟨hrel.1.replace_smul i hh, hrel.2.1, fun k x ↦ ?_⟩
  rw [hrel.2.2 k x]
  apply le_antisymm
  · refine spanDistribution_le_of_forall_mem fun a ↦ ?_
    refine Fin.addCases (fun b ↦ ?_) (fun b ↦ ?_) a
    · have hgen : partialFrame Z X' k.castSucc (Fin.castAdd k.castSucc.1 b) = Z b := by
        simp [partialFrame, Fin.append_left]
      have hgen0 : partialFrame Z X k.castSucc (Fin.castAdd k.castSucc.1 b) = Z b := by
        simp [partialFrame, Fin.append_left]
      rw [hgen0, ← hgen]
      exact generator_mem_spanDistribution (partialFrame Z X' k.castSucc)
        (Fin.castAdd k.castSucc.1 b) x
    · by_cases hbi : b.1 = i.1
      · have hsub : (⟨b.1, lt_of_lt_of_le b.2 (Nat.le_of_lt_succ k.castSucc.2)⟩ : Fin m) = i :=
          Fin.ext hbi
        have hgen : partialFrame Z X' k.castSucc (Fin.natAdd r b) x = h x • X i x := by
          simp [partialFrame, Fin.append_right, X', hsub]
        have hXi_eq : X i x = (h x)⁻¹ • partialFrame Z X' k.castSucc (Fin.natAdd r b) x := by
          rw [hgen, smul_smul, inv_mul_cancel₀ (hh x), one_smul]
        have hpa : partialFrame Z X k.castSucc (Fin.natAdd r b) x = X i x := by
          simp [partialFrame, Fin.append_right, hsub]
        rw [hpa, hXi_eq]
        exact Submodule.smul_mem _ _
          (generator_mem_spanDistribution (partialFrame Z X' k.castSucc) (Fin.natAdd r b) x)
      · let idx_b : Fin m := ⟨b.1, lt_of_lt_of_le b.2 (Nat.le_of_lt_succ k.castSucc.2)⟩
        have hne_bi : idx_b ≠ i := Fin.ne_of_val_ne (by dsimp [idx_b]; exact hbi)
        have hgen : partialFrame Z X' k.castSucc (Fin.natAdd r b) =
            partialFrame Z X k.castSucc (Fin.natAdd r b) := by
          simp only [partialFrame, Fin.append_right, X']
          exact Function.update_of_ne hne_bi _ _
        rw [← hgen]
        exact generator_mem_spanDistribution (partialFrame Z X' k.castSucc) (Fin.natAdd r b) x
  · refine spanDistribution_le_of_forall_mem fun a ↦ ?_
    refine Fin.addCases (fun b ↦ ?_) (fun b ↦ ?_) a
    · have hgen : partialFrame Z X k.castSucc (Fin.castAdd k.castSucc.1 b) = Z b := by
        simp [partialFrame, Fin.append_left]
      have hgen' : partialFrame Z X' k.castSucc (Fin.castAdd k.castSucc.1 b) = Z b := by
        simp [partialFrame, Fin.append_left]
      rw [hgen', ← hgen]
      exact generator_mem_spanDistribution (partialFrame Z X k.castSucc)
        (Fin.castAdd k.castSucc.1 b) x
    · by_cases hbi : b.1 = i.1
      · have hsub : (⟨b.1, lt_of_lt_of_le b.2 (Nat.le_of_lt_succ k.castSucc.2)⟩ : Fin m) = i :=
          Fin.ext hbi
        have hgen : partialFrame Z X' k.castSucc (Fin.natAdd r b) x = h x • X i x := by
          simp [partialFrame, Fin.append_right, X', hsub]
        rw [hgen]
        have hpa : partialFrame Z X k.castSucc (Fin.natAdd r b) x = X i x := by
          simp [partialFrame, Fin.append_right, hsub]
        rw [← hpa]
        exact Submodule.smul_mem _ _
          (generator_mem_spanDistribution (partialFrame Z X k.castSucc) (Fin.natAdd r b) x)
      · let idx_b : Fin m := ⟨b.1, lt_of_lt_of_le b.2 (Nat.le_of_lt_succ k.castSucc.2)⟩
        have hne_bi : idx_b ≠ i := Fin.ne_of_val_ne (by dsimp [idx_b]; exact hbi)
        have hgen : partialFrame Z X' k.castSucc (Fin.natAdd r b) =
            partialFrame Z X k.castSucc (Fin.natAdd r b) := by
          simp only [partialFrame, Fin.append_right, X']
          exact Function.update_of_ne hne_bi _ _
        rw [hgen]
        exact generator_mem_spanDistribution (partialFrame Z X k.castSucc) (Fin.natAdd r b) x

end Section3_1

section Section3_2

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Reverses the indexing of a finite tuple `Fin k → α`. -/
private def revTuple {α : Type*} {k : ℕ} (V : Fin k → α) : Fin k → α :=
  fun i ↦ V i.rev

/-- Repeated interior contraction of a smooth `(d + k)`-form with `V (Fin.last (k - 1)), ..., V 0`.
When applied to `revTuple V₀`, this inserts `V₀ 0, ..., V₀ (k - 1)` into the first `k` slots in
order. -/
private def interiorMany : ∀ {d k : ℕ},
    SmoothForm I M ℝ (d + k) → (Fin k → SmoothVF I M) → SmoothForm I M ℝ d
  | _, 0, φ, _ => φ
  | d, k + 1, φ, V =>
      interiorMany (d := d) (k := k) (φ.interior (V (Fin.last k))) (Fin.init V)

private theorem interiorMany_apply : ∀ {d k : ℕ}
    (φ : SmoothForm I M ℝ (d + k)) (V : Fin k → SmoothVF I M) (x : M)
    (w : Fin d → TangentSpace I x),
    (interiorMany (d := d) (k := k) φ V).1 x w =
      φ.1 x (fun j : Fin (d + k) ↦
        if hj : j.1 < k then V ⟨k - 1 - j.1, by omega⟩ x else w ⟨j.1 - k, by omega⟩)
  | _, 0, φ, _, x, w => by
      simp [interiorMany]
  | d, k + 1, φ, V, x, w => by
      simp only [interiorMany]
      rw [interiorMany_apply, SmoothForm.interior_apply]
      congr 1
      ext j
      rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
      · have hj_eq : j = 0 := Fin.ext hj0
        subst hj_eq
        simp [Fin.last]
      · obtain ⟨u, rfl⟩ := Fin.eq_succ_of_ne_zero (Fin.ne_of_val_ne (Nat.ne_of_gt hjpos))
        simp only [Matrix.cons_val_succ]
        by_cases hu : u.1 < k
        · have hu1 : u.1 + 1 < k + 1 := Nat.succ_lt_succ hu
          simp only [hu, hu1, ↓reduceDIte, Fin.init, Fin.val_succ]
          congr 1
          exact congrArg V (Fin.ext (by simp only [Fin.val_castSucc]; omega))
        · have hu1 : ¬ (u.1 + 1 < k + 1) := by omega
          simp only [hu, hu1, ↓reduceDIte, Fin.val_succ]
          exact congrArg w (Fin.ext (by dsimp; omega))

private theorem interiorMany_rev_apply {d k : ℕ}
    (φ : SmoothForm I M ℝ (d + k)) (V : Fin k → SmoothVF I M) (x : M)
    (w : Fin d → TangentSpace I x) :
    (interiorMany (d := d) (k := k) φ (revTuple V)).1 x w =
      φ.1 x (fun j : Fin (d + k) ↦
        if hj : j.1 < k then V ⟨j.1, hj⟩ x else w ⟨j.1 - k, by omega⟩) := by
  rw [interiorMany_apply]
  congr 1
  ext j
  by_cases hj : j.1 < k
  · simp only [hj, ↓reduceDIte, revTuple]
    congr 2
    have hrev := Fin.val_rev (⟨k - 1 - j.1, by omega⟩ : Fin k)
    apply Fin.ext
    dsimp
    omega
  · simp [hj]

/-- The frame determinant $\Delta := X_{n-r} \lrcorner \cdots \lrcorner X_1 \lrcorner Z_r
\lrcorner \cdots \lrcorner Z_1 \lrcorner \boldsymbol{\Omega}$. -/
@[expose] def frameDet {r m : ℕ} (Omega : SmoothForm I M ℝ (r + m))
    (Z : Fin r → SmoothVF I M) (X : Fin m → SmoothVF I M) (x : M) : ℝ :=
  Omega.1 x (Fin.append (fun i ↦ Z i x) (fun j ↦ X j x))

/-- Pointwise evaluation of `frameDet Omega Z X x`. -/
theorem frameDet_apply {r m : ℕ} (Omega : SmoothForm I M ℝ (r + m))
    (Z : Fin r → SmoothVF I M) (X : Fin m → SmoothVF I M) (x : M) :
    frameDet Omega Z X x = Omega.1 x (Fin.append (fun i ↦ Z i x) (fun j ↦ X j x)) :=
  rfl

/-- Non-vanishing of `frameDet Omega Z X` when `Omega` is a nowhere-vanishing top-degree form and
`Fin.append Z X` is pointwise linearly independent. -/
theorem frameDet_ne_zero [FiniteDimensional ℝ E] {r m : ℕ}
    (hr : Module.finrank ℝ E = r + m)
    {Omega : SmoothForm I M ℝ (r + m)} (hOmega : ∀ x : M, Omega.1 x ≠ 0)
    {Z : Fin r → SmoothVF I M} {X : Fin m → SmoothVF I M}
    (hind : ∀ x : M, LinearIndependent ℝ (fun j : Fin (r + m) ↦ Fin.append Z X j x))
    (x : M) :
    frameDet Omega Z X x ≠ 0 := by
  intro hdet0
  apply hOmega x
  let b : Fin (r + m) → TangentSpace I x := fun j ↦ Fin.append Z X j x
  have hb_li : LinearIndependent ℝ b := hind x
  have hfin : Module.finrank ℝ (TangentSpace I x) = r + m := hr
  have hb_top : Submodule.span ℝ (Set.range b) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hb_li, Fintype.card_fin, hfin]
  let bas : Module.Basis (Fin (r + m)) ℝ (TangentSpace I x) := Module.Basis.mk hb_li hb_top.ge
  ext u
  have hu_expand : ∀ a : Fin (r + m), u a = ∑ j : Fin (r + m), bas.repr (u a) j • b j := by
    intro a
    have h := bas.sum_repr (u a)
    simpa [bas, Module.Basis.coe_mk] using h.symm
  have hmult : (Omega.1 x) u =
      ∑ f : Fin (r + m) → Fin (r + m), (∏ a : Fin (r + m), bas.repr (u a) (f a)) *
        Omega.1 x (b ∘ f) := by
    conv_lhs => rw [show u = fun a ↦ ∑ j : Fin (r + m), bas.repr (u a) j • b j from
      funext hu_expand]
    have hpi := (Omega.1 x).toMultilinearMap.map_sum_finset
      (fun a (j : Fin (r + m)) ↦ bas.repr (u a) j • b j)
      (fun _ : Fin (r + m) ↦ (Finset.univ : Finset (Fin (r + m))))
    rw [Fintype.piFinset_univ] at hpi
    have hpi' : ((Omega.1 x) fun a ↦ ∑ j, bas.repr (u a) j • b j) =
        ∑ f : Fin (r + m) → Fin (r + m), (Omega.1 x) fun a ↦ bas.repr (u a) (f a) • b (f a) :=
      hpi
    rw [hpi']
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    have hsmul := (Omega.1 x).toMultilinearMap.map_smul_univ
      (fun a ↦ bas.repr (u a) (f a)) (fun a ↦ b (f a))
    have hsmul' : (Omega.1 x) (fun a ↦ bas.repr (u a) (f a) • b (f a)) =
        (∏ a : Fin (r + m), bas.repr (u a) (f a)) * Omega.1 x (b ∘ f) := hsmul
    exact hsmul'
  change (Omega.1 x) u = 0
  rw [hmult]
  refine Finset.sum_eq_zero fun f _ ↦ ?_
  by_cases hinj : Function.Injective f
  · let σ : Equiv.Perm (Fin (r + m)) :=
      Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩)
    have hfσ : b ∘ f = b ∘ σ := rfl
    have hperm := (Omega.1 x).map_perm b σ
    change (Omega.1 x) (b ∘ σ) = (Equiv.Perm.sign σ : ℤ) • Omega.1 x b at hperm
    rw [hfσ, hperm]
    have hb_eq : b = Fin.append (fun i ↦ Z i x) (fun j ↦ X j x) := by
      ext j
      refine Fin.addCases (fun a ↦ by simp [b]) (fun c ↦ by simp [b]) j
    have hOb : Omega.1 x b = 0 := by
      rw [hb_eq]
      exact hdet0
    rw [hOb, smul_zero, mul_zero]
  · obtain ⟨a₁, a₂, hfa, hne⟩ : ∃ a₁ a₂, f a₁ = f a₂ ∧ a₁ ≠ a₂ := by
      unfold Function.Injective at hinj
      push Not at hinj
      exact hinj
    have h0 : Omega.1 x (b ∘ f) = 0 :=
      (Omega.1 x).map_eq_zero_of_eq (b ∘ f) (congrArg b hfa) hne
    rw [h0, mul_zero]

/-- The contracted 1-form $\omega_i$, obtained by contracting `Omega`
with $Z_0,\ldots,Z_{r-1}$ and $X_0,\ldots,\widehat{X_i},\ldots,X_{m-1}$. -/
def contractedOneForm {r m : ℕ} (Omega : SmoothForm I M ℝ (r + m))
    (Z : Fin r → SmoothVF I M) (X : Fin m → SmoothVF I M) (i : Fin m) :
    SmoothForm I M ℝ 1 :=
  have hm : 1 ≤ m := Nat.one_le_of_lt i.2
  have hdeg : r + m = 1 + (r + (m - 1)) := by omega
  let Omega' : SmoothForm I M ℝ (1 + (r + (m - 1))) :=
    LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm I M ℝ n) hdeg Omega
  let i' : Fin (m - 1 + 1) := i.cast (Nat.sub_add_cancel hm).symm
  let X_omit : Fin (m - 1) → SmoothVF I M :=
    fun b ↦ X ((i'.succAbove b).cast (Nat.sub_add_cancel hm))
  interiorMany (d := 1) (k := r + (m - 1)) Omega' (revTuple (Fin.append Z X_omit))

private theorem smoothForm_cast_apply {a b : ℕ} (h : a = b) (φ : SmoothForm I M ℝ a)
    (x : M) (u : Fin b → TangentSpace I x) :
    (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm I M ℝ n) h φ).1 x u =
      φ.1 x (u ∘ Fin.cast h) := by
  subst h
  rfl

/-- Pointwise evaluation of `contractedOneForm Omega Z X i` on `![v]`. -/
private theorem contractedOneForm_apply_vec {r m : ℕ} (Omega : SmoothForm I M ℝ (r + m))
    (Z : Fin r → SmoothVF I M) (X : Fin m → SmoothVF I M) (i : Fin m)
    (x : M) (v : TangentSpace I x) :
    (contractedOneForm Omega Z X i).1 x ![v] =
      Omega.1 x ((Fin.append (fun a : Fin r ↦ Z a x)
        (Fin.snoc (fun b : Fin (m - 1) ↦
          X (((i.cast (Nat.sub_add_cancel (Nat.one_le_of_lt i.2)).symm).succAbove b).cast
            (Nat.sub_add_cancel (Nat.one_le_of_lt i.2))) x) v)) ∘
        Fin.cast (by have := Nat.one_le_of_lt i.2; omega)) := by
  dsimp [contractedOneForm]
  rw [interiorMany_rev_apply, smoothForm_cast_apply]
  congr 1
  ext j
  have hj_lt : j.1 < r + m := j.2
  have hm : 1 ≤ m := Nat.one_le_of_lt i.2
  simp only [Function.comp_apply, Fin.val_cast]
  let k1 : Fin (r + (m - 1 + 1)) := j.cast (by omega)
  change (if hj : j.1 < r + (m - 1) then _ else _) =
    Fin.append (fun a : Fin r ↦ Z a x)
      (Fin.snoc (fun b : Fin (m - 1) ↦
        X (((i.cast (Nat.sub_add_cancel hm).symm).succAbove b).cast
          (Nat.sub_add_cancel hm)) x) v) k1
  by_cases hj : j.1 < r + (m - 1)
  · simp only [hj, ↓reduceDIte]
    let k0 : Fin (r + (m - 1)) := ⟨j.1, hj⟩
    by_cases hjr : j.1 < r
    · have hk0 : k0 = Fin.castAdd (m - 1) ⟨j.1, hjr⟩ := Fin.ext rfl
      have hk1 : k1 = Fin.castAdd (m - 1 + 1) ⟨j.1, hjr⟩ := Fin.ext rfl
      change (Fin.append Z _ k0) x = _
      rw [hk0, hk1, Fin.append_left, Fin.append_left]
    · have hk0 : k0 = Fin.natAdd r ⟨j.1 - r, by omega⟩ := Fin.ext (by simp [k0]; omega)
      have hk1 : k1 = Fin.natAdd r (⟨j.1 - r, by omega⟩ : Fin (m - 1)).castSucc :=
        Fin.ext (by simp [k1]; omega)
      change (Fin.append Z _ k0) x = _
      rw [hk0, hk1, Fin.append_right, Fin.append_right, Fin.snoc_castSucc]
  · simp only [hj, ↓reduceDIte]
    have h0 : (⟨j.1 - (r + (m - 1)), by omega⟩ : Fin 1) = 0 := Fin.ext (by simp; omega)
    have hk1 : k1 = Fin.natAdd r (Fin.last (m - 1)) := Fin.ext (by simp [k1]; omega)
    rw [h0, hk1, Fin.append_right, Fin.snoc_last]
    rfl

/-- Permutation moving the last element of `Fin (p + 1)` into position `i`. -/
private def insertLastPerm {p : ℕ} (i : Fin (p + 1)) : Equiv.Perm (Fin (p + 1)) where
  toFun := Fin.lastCases i i.succAbove
  invFun := Fin.succAboveCases i (Fin.last p) Fin.castSucc
  left_inv := Fin.lastCases (by simp) (fun b ↦ by simp)
  right_inv := Fin.succAboveCases i (by simp) (fun b ↦ by simp)

private theorem sign_insertLastPerm_aux : ∀ (d p : ℕ) (i : Fin (p + 1)),
    p - i.1 = d → Equiv.Perm.sign (insertLastPerm i) = (-1 : ℤˣ) ^ d
  | 0, p, i, h => by
      have hi : i = Fin.last p := Fin.ext (by have := i.2; simp; omega)
      subst hi
      have h1 : insertLastPerm (Fin.last p) = 1 := by
        ext a
        refine Fin.lastCases ?_ ?_ a
        · simp [insertLastPerm]
        · intro b; simp [insertLastPerm]
      rw [h1, Equiv.Perm.sign_one, pow_zero]
  | d + 1, p, i, h => by
      have hip : i.1 < p := by have := i.2; omega
      let i' : Fin (p + 1) := ⟨i.1 + 1, by omega⟩
      have hi'_val : i'.1 = i.1 + 1 := rfl
      have hii' : i ≠ i' := Fin.ne_of_val_ne (by omega)
      have hdecomp : insertLastPerm i = Equiv.swap i i' * insertLastPerm i' := by
        ext a
        refine Fin.lastCases ?_ ?_ a
        · dsimp only [insertLastPerm, Equiv.Perm.coe_mul, Function.comp_apply]
          simp [Equiv.swap_apply_right]
        · intro b
          have hb_lt : b.1 < p := b.2
          simp only [insertLastPerm, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.coe_fn_mk,
            Fin.lastCases_castSucc]
          rcases lt_trichotomy b.1 i.1 with hlt | heq | hgt
          · have h1 : i'.succAbove b = b.castSucc :=
              Fin.succAbove_of_castSucc_lt i' b (Fin.mk_lt_mk.mpr (by simp; omega))
            have h2 : i.succAbove b = b.castSucc :=
              Fin.succAbove_of_castSucc_lt i b (Fin.mk_lt_mk.mpr hlt)
            have hne1 : b.castSucc ≠ i := Fin.ne_of_val_ne (by simp; omega)
            have hne2 : b.castSucc ≠ i' := Fin.ne_of_val_ne (by simp [hi'_val]; omega)
            rw [h1, h2, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
          · have h1 : i'.succAbove b = i := by
              rw [Fin.succAbove_of_castSucc_lt i' b (Fin.mk_lt_mk.mpr (by simp; omega))]
              exact Fin.ext (by simp [heq])
            have h2 : i.succAbove b = i' := by
              rw [Fin.succAbove_of_le_castSucc i b (Fin.mk_le_mk.mpr (by omega))]
              exact Fin.ext (by simp [i', heq])
            rw [h1, h2, Equiv.swap_apply_left]
          · have h1 : i'.succAbove b = b.succ :=
              Fin.succAbove_of_le_castSucc i' b (Fin.mk_le_mk.mpr (by simp; omega))
            have h2 : i.succAbove b = b.succ :=
              Fin.succAbove_of_le_castSucc i b (Fin.mk_le_mk.mpr (by omega))
            have hne1 : b.succ ≠ i := Fin.ne_of_val_ne (by simp; omega)
            have hne2 : b.succ ≠ i' := Fin.ne_of_val_ne (by simp [hi'_val]; omega)
            rw [h1, h2, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      rw [hdecomp, map_mul, Equiv.Perm.sign_swap hii',
        sign_insertLastPerm_aux d p i' (by dsimp [i']; omega), pow_succ']

private theorem sign_insertLastPerm {p : ℕ} (i : Fin (p + 1)) :
    Equiv.Perm.sign (insertLastPerm i) = (-1 : ℤˣ) ^ (p - i.1) :=
  sign_insertLastPerm_aux (p - i.1) p i rfl

/-- Contracting `contractedOneForm Omega Z X i` with any `Z k` gives `0`. -/
theorem contractOneForm_contractedOneForm_Z {r m : ℕ} (Omega : SmoothForm I M ℝ (r + m))
    (Z : Fin r → SmoothVF I M) (X : Fin m → SmoothVF I M) (i : Fin m)
    (k : Fin r) (x : M) :
    contractOneForm (Z k) (contractedOneForm Omega Z X i) x = 0 := by
  rw [contractOneForm_apply, contractedOneForm_apply_vec]
  have hm : 1 ≤ m := Nat.one_le_of_lt i.2
  have hdeg : r + m = r + (m - 1 + 1) := by omega
  let idx1 : Fin (r + m) := (Fin.castAdd (m - 1 + 1) k).cast hdeg.symm
  let idx2 : Fin (r + m) := (Fin.natAdd r (Fin.last (m - 1))).cast hdeg.symm
  have hne : idx1 ≠ idx2 := by
    intro h0
    have := congrArg Fin.val h0
    simp [idx1, idx2] at this
    omega
  have heq : ((Fin.append (fun a : Fin r ↦ Z a x)
      (Fin.snoc (fun b : Fin (m - 1) ↦
        X (((i.cast (Nat.sub_add_cancel hm).symm).succAbove b).cast
          (Nat.sub_add_cancel hm)) x) (Z k x))) ∘
      Fin.cast hdeg) idx1 =
    ((Fin.append (fun a : Fin r ↦ Z a x)
      (Fin.snoc (fun b : Fin (m - 1) ↦
        X (((i.cast (Nat.sub_add_cancel hm).symm).succAbove b).cast
          (Nat.sub_add_cancel hm)) x) (Z k x))) ∘
      Fin.cast hdeg) idx2 := by
    simp only [idx1, idx2, Function.comp_apply, Fin.cast_cast, Fin.cast_refl, id_eq,
      Fin.append_left, Fin.append_right, Fin.snoc_last]
  exact (Omega.1 x).map_eq_zero_of_eq _ heq hne

/-- Contracting `contractedOneForm Omega Z X i` with `X j` gives `(-1)^(m - 1 - i.1) * Δ` when
`i = j` and `0` otherwise (Eqs. (16)–(19)). -/
theorem contractOneForm_contractedOneForm_X {r m : ℕ} (Omega : SmoothForm I M ℝ (r + m))
    (Z : Fin r → SmoothVF I M) (X : Fin m → SmoothVF I M) (i j : Fin m) (x : M) :
    contractOneForm (X j) (contractedOneForm Omega Z X i) x =
      if i = j then (-1 : ℝ) ^ (m - 1 - i.1) * frameDet Omega Z X x else 0 := by
  rw [contractOneForm_apply, contractedOneForm_apply_vec]
  obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, (Nat.sub_add_cancel (Nat.one_le_of_lt i.2)).symm⟩
  simp only [Nat.add_sub_cancel, Fin.cast_refl, id_eq]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    let τ : Equiv.Perm (Fin (p + 1)) := insertLastPerm i
    let σ : Equiv.Perm (Fin (r + (p + 1))) :=
      (finSumFinEquiv (m := r) (n := p + 1)).permCongr (Equiv.Perm.sumCongr 1 τ)
    let v1 : Fin (r + (p + 1)) → TangentSpace I x :=
      (Fin.append (fun a : Fin r ↦ Z a x)
        (Fin.snoc (fun b : Fin p ↦ X (i.succAbove b) x) (X i x))) ∘ Fin.cast rfl
    let v2 : Fin (r + (p + 1)) → TangentSpace I x :=
      Fin.append (fun a : Fin r ↦ Z a x) (fun b : Fin (p + 1) ↦ X b x)
    have hperm : v1 = v2 ∘ σ := by
      ext u
      refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) u
      · have hσ : σ (Fin.castAdd (p + 1) a) = Fin.castAdd (p + 1) a := by
          simp [σ, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_castAdd]
        simp [v1, v2, hσ]
      · have hσ : σ (Fin.natAdd r b) = Fin.natAdd r (τ b) := by
          simp [σ, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_natAdd]
        simp only [v1, v2, Function.comp_apply, Fin.cast_refl, id_eq]
        rw [hσ]
        simp only [Fin.append_right]
        refine Fin.lastCases ?_ ?_ b
        · simp [τ, insertLastPerm]
        · intro c
          simp [τ, insertLastPerm]
    have hmap := (Omega.1 x).map_perm v2 σ
    change (Omega.1 x) (v2 ∘ σ) = (Equiv.Perm.sign σ : ℤ) • Omega.1 x v2 at hmap
    change (Omega.1 x) v1 = (-1 : ℝ) ^ (p - i.1) * Omega.1 x v2
    rw [hperm, hmap]
    have hsign : Equiv.Perm.sign σ = (-1 : ℤˣ) ^ (p - i.1) := by
      dsimp [σ]
      rw [Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr, Equiv.Perm.sign_one, one_mul,
        sign_insertLastPerm]
    rw [hsign, zsmul_eq_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
      Int.cast_pow, Int.cast_neg, Int.cast_one]
  · simp only [hij, ↓reduceIte]
    obtain ⟨b, hb⟩ : ∃ b : Fin p, i.succAbove b = j := by
      rcases lt_trichotomy j.1 i.1 with hlt | heq | hgt
      · refine ⟨⟨j.1, by have := i.2; omega⟩, Fin.ext ?_⟩
        rw [Fin.succAbove_of_castSucc_lt i _ (Fin.mk_lt_mk.mpr hlt)]
        rfl
      · exact False.elim (hij (Fin.ext heq.symm))
      · refine ⟨⟨j.1 - 1, by have := j.2; omega⟩, Fin.ext ?_⟩
        rw [Fin.succAbove_of_le_castSucc i _ (Fin.mk_le_mk.mpr (by dsimp; omega))]
        dsimp
        omega
    let idx1 : Fin (r + (p + 1)) := Fin.natAdd r b.castSucc
    let idx2 : Fin (r + (p + 1)) := Fin.natAdd r (Fin.last p)
    have hne : idx1 ≠ idx2 := by
      intro h0
      have := congrArg Fin.val h0
      simp [idx1, idx2] at this
      omega
    have heq : ((Fin.append (fun a : Fin r ↦ Z a x)
        (Fin.snoc (fun c : Fin p ↦ X (i.succAbove c) x) (X j x))) ∘ Fin.cast rfl) idx1 =
      ((Fin.append (fun a : Fin r ↦ Z a x)
        (Fin.snoc (fun c : Fin p ↦ X (i.succAbove c) x) (X j x))) ∘ Fin.cast rfl) idx2 := by
      simp only [idx1, idx2, Function.comp_apply, Fin.cast_refl, id_eq,
        Fin.append_right, Fin.snoc_castSucc, Fin.snoc_last, hb]
    exact (Omega.1 x).map_eq_zero_of_eq _ heq hne

/-- Smoothness of `frameDet Omega Z X` when `m ≥ 1`. -/
private def frameDetSmoothOfPos {r m : ℕ} (hm : 1 ≤ m) (Omega : SmoothForm I M ℝ (r + m))
    (Z : Fin r → SmoothVF I M) (X : Fin m → SmoothVF I M) : C^∞⟮I, M; ℝ⟯ :=
  let ilast : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩
  contractOneForm (X ilast) (contractedOneForm Omega Z X ilast)

private theorem frameDetSmoothOfPos_apply {r m : ℕ} (hm : 1 ≤ m)
    (Omega : SmoothForm I M ℝ (r + m)) (Z : Fin r → SmoothVF I M) (X : Fin m → SmoothVF I M)
    (x : M) :
    frameDetSmoothOfPos hm Omega Z X x = frameDet Omega Z X x := by
  dsimp [frameDetSmoothOfPos]
  rw [contractOneForm_contractedOneForm_X]
  simp only [↓reduceIte, Nat.sub_self, pow_zero, one_mul]

/-- Smooth reciprocal of `frameDet Omega Z X` when `m ≥ 1` and `frameDet` is nowhere-vanishing. -/
def frameDetInvOfPos {r m : ℕ} (hm : 1 ≤ m) (Omega : SmoothForm I M ℝ (r + m))
    (Z : Fin r → SmoothVF I M) (X : Fin m → SmoothVF I M)
    (hdet : ∀ x : M, frameDet Omega Z X x ≠ 0) : C^∞⟮I, M; ℝ⟯ :=
  let detFn := frameDetSmoothOfPos hm Omega Z X
  have hdet' : ∀ x : M, detFn x ≠ 0 := fun x ↦ by
    rw [frameDetSmoothOfPos_apply]
    exact hdet x
  ⟨fun x ↦ (detFn x)⁻¹, detFn.contMDiff.inv₀ hdet'⟩

private theorem frameDetInvOfPos_apply {r m : ℕ} (hm : 1 ≤ m)
    (Omega : SmoothForm I M ℝ (r + m)) (Z : Fin r → SmoothVF I M) (X : Fin m → SmoothVF I M)
    (hdet : ∀ x : M, frameDet Omega Z X x ≠ 0) (x : M) :
    frameDetInvOfPos hm Omega Z X hdet x = (frameDet Omega Z X x)⁻¹ := by
  change (frameDetSmoothOfPos hm Omega Z X x)⁻¹ = _
  rw [frameDetSmoothOfPos_apply]

/-- The normalized 1-forms $\sigma_i := \frac{(-1)^{n-r-i}}{\Delta}\omega_i$. -/
def normalizedOneForm {r m : ℕ} (Omega : SmoothForm I M ℝ (r + m))
    (Z : Fin r → SmoothVF I M) (X : Fin m → SmoothVF I M)
    (hdet : ∀ x : M, frameDet Omega Z X x ≠ 0) (i : Fin m) : SmoothForm I M ℝ 1 :=
  have hm : 1 ≤ m := Nat.one_le_of_lt i.2
  ((-1 : ℝ) ^ (m - 1 - i.1)) •
    (frameDetInvOfPos hm Omega Z X hdet • contractedOneForm Omega Z X i)

private theorem smul_contMDiffMap_apply_vec (f : C^∞⟮I, M; ℝ⟯) (φ : SmoothForm I M ℝ 1)
    (x : M) (v : TangentSpace I x) :
    (f • φ).1 x ![v] = f x * φ.1 x ![v] := by
  rw [SmoothForm.smul_contMDiffMap_apply, smul_eq_mul]

private theorem normalizedOneForm_apply_vec {r m : ℕ} (Omega : SmoothForm I M ℝ (r + m))
    (Z : Fin r → SmoothVF I M) (X : Fin m → SmoothVF I M)
    (hdet : ∀ x : M, frameDet Omega Z X x ≠ 0) (i : Fin m)
    (x : M) (v : TangentSpace I x) :
    (normalizedOneForm Omega Z X hdet i).1 x ![v] =
      (-1 : ℝ) ^ (m - 1 - i.1) * ((frameDet Omega Z X x)⁻¹ *
        (contractedOneForm Omega Z X i).1 x ![v]) := by
  dsimp only [normalizedOneForm]
  rw [SmoothForm.smul_toRoughForm, Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
    smul_contMDiffMap_apply_vec, frameDetInvOfPos_apply]
  simp only [smul_eq_mul]

/-- Eq. (19): $\langle X_1,\ldots,X_{n-r}\rangle$ and
$\langle \sigma_1,\ldots,\sigma_{n-r}\rangle$ are dually $\mathcal{Z}$-related if they are
$\mathcal{Z}$-related and $X_i \lrcorner \sigma_j = \delta_{ij}$. -/
@[expose] def AreDuallyZRelated {r m : ℕ} (Z : Fin r → SmoothVF I M) (X : Fin m → SmoothVF I M)
    (sigma : Fin m → SmoothForm I M ℝ 1) : Prop :=
  AreZRelated Z X sigma ∧
    ∀ i j : Fin m, ∀ x : M, contractOneForm (X i) (sigma j) x = if i = j then 1 else 0

/-- Duality relations $Z_k \lrcorner \sigma_i = 0$ and $X_i \lrcorner \sigma_j = \delta_{ij}$ for
`normalizedOneForm`. -/
theorem normalizedOneForm_duality {r m : ℕ} (Omega : SmoothForm I M ℝ (r + m))
    (Z : Fin r → SmoothVF I M) (X : Fin m → SmoothVF I M)
    (hdet : ∀ x : M, frameDet Omega Z X x ≠ 0) :
    (∀ (k : Fin r) (i : Fin m) (x : M),
      contractOneForm (Z k) (normalizedOneForm Omega Z X hdet i) x = 0) ∧
    (∀ (i j : Fin m) (x : M),
      contractOneForm (X i) (normalizedOneForm Omega Z X hdet j) x = if i = j then 1 else 0) := by
  refine ⟨fun k i x ↦ ?_, fun i j x ↦ ?_⟩
  · have h0 := contractOneForm_contractedOneForm_Z Omega Z X i k x
    rw [contractOneForm_apply] at h0 ⊢
    rw [normalizedOneForm_apply_vec, h0, mul_zero, mul_zero]
  · have hX := contractOneForm_contractedOneForm_X Omega Z X j i x
    rw [contractOneForm_apply] at hX ⊢
    rw [normalizedOneForm_apply_vec, hX]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      have hsign : (-1 : ℝ) ^ (m - 1 - i.1) * (-1 : ℝ) ^ (m - 1 - i.1) = 1 := by
        rw [← mul_pow]
        norm_num
      calc
        (-1 : ℝ) ^ (m - 1 - i.1) * ((frameDet Omega Z X x)⁻¹ *
            ((-1 : ℝ) ^ (m - 1 - i.1) * frameDet Omega Z X x))
            = ((-1 : ℝ) ^ (m - 1 - i.1) * (-1 : ℝ) ^ (m - 1 - i.1)) *
                ((frameDet Omega Z X x)⁻¹ * frameDet Omega Z X x) := by ring
        _ = 1 * 1 := by rw [hsign, inv_mul_cancel₀ (hdet x)]
        _ = 1 := one_mul 1
    · have hji : j ≠ i := Ne.symm hij
      simp only [hij, hji, ↓reduceIte, mul_zero]

private theorem oneForm_apply_sub {alpha : SmoothForm I M ℝ 1} {x : M}
    (v w : TangentSpace I x) :
    alpha.1 x ![v - w] = alpha.1 x ![v] - alpha.1 x ![w] := by
  have hupd : (![v - w] : Fin 1 → TangentSpace I x) = Function.update ![v] 0 (v - w) := by
    ext j; fin_cases j; rfl
  have h0 : Function.update (![v] : Fin 1 → TangentSpace I x) 0 v = ![v] := by
    ext j; fin_cases j; rfl
  have h1 : Function.update (![v] : Fin 1 → TangentSpace I x) 0 w = ![w] := by
    ext j; fin_cases j; rfl
  have h := (alpha.1 x).map_update_sub ![v] 0 v w
  rw [← hupd, h0, h1] at h
  exact h

end Section3_2

section Section3_3

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A nowhere-vanishing 1-form generating a differentially closed Pfaffian system
($d\eta = \theta \wedge \eta$) is Frobenius integrable ($d\eta \wedge \eta = 0$). -/
theorem isFrobeniusIntegrableOneForm_of_isDifferentiallyClosedPfaffian_one
    {eta : SmoothForm I M ℝ 1} (heta : ∀ x : M, eta.1 x ≠ 0)
    (h : IsDifferentiallyClosedPfaffian (fun _ : Fin 1 ↦ eta)) :
    IsFrobeniusIntegrableOneForm eta := by
  obtain ⟨theta, htheta⟩ := h 0
  rw [isFrobeniusIntegrableOneForm_iff_ker heta]
  intro x v hv w hw
  rw [htheta x, Finset.univ_unique, Finset.sum_singleton, RoughForm.wedge_apply_one_one,
    RoughForm.mem_ker.mp hv, RoughForm.mem_ker.mp hw]
  ring

/-- Step 2 of the integration procedure: for any
$\mathcal{C}^{\infty}$-structure of 1-forms $\langle \omega_1,\ldots,\omega_{k+1}\rangle$ for
$\mathcal{Z}$, the last 1-form $\omega_{k+1}$ is Frobenius integrable, and any smooth function
$I_{k+1}$ with $dI_{k+1} = \mu\,\omega_{k+1}$ ($\mu \neq 0$) is a first integral of
$\mathcal{Z}$. -/
theorem isFrobeniusIntegrableOneForm_last {r k : ℕ}
    {Z : Fin r → SmoothVF I M} {eta : Fin (k + 1) → SmoothForm I M ℝ 1}
    (heta : IsCInfStructureOfForms Z eta) :
    IsFrobeniusIntegrableOneForm (eta (Fin.last k)) ∧
      ∀ (I_last mu : C^∞⟮I, M; ℝ⟯), (∀ x : M, mu x ≠ 0) →
        mextDerivₗ I 0 (SmoothForm.ofFunction I_last) = mu • eta (Fin.last k) →
        ∀ i : Fin r, ∀ x : M, vfDeriv (Z i) I_last x = 0 := by
  refine ⟨?_, fun I_last mu _ hdI i x ↦ ?_⟩
  · apply isFrobeniusIntegrableOneForm_of_isDifferentiallyClosedPfaffian_one
      (fun x ↦ (heta.1 x).ne_zero (Fin.last k))
    intro _
    let j0 : Fin (k + 1 - (Fin.last k).castSucc.1) := ⟨0, by simp⟩
    obtain ⟨theta, htheta⟩ := heta.2.2 (Fin.last k) j0
    have hidx0 : (⟨(Fin.last k).castSucc.1 + 0, by simp⟩ : Fin (k + 1)) = Fin.last k :=
      Fin.ext (by simp)
    refine ⟨fun _ ↦ theta j0, fun x ↦ ?_⟩
    have hx := htheta x
    have hj0_val : j0.1 = 0 := rfl
    have htail_j0 : tailForms eta (Fin.last k).castSucc j0 = eta (Fin.last k) := by
      simp only [tailForms, hj0_val, hidx0]
    rw [htail_j0] at hx
    rw [hx, Finset.sum_eq_single j0]
    · simp only [htail_j0, Finset.univ_unique, Finset.sum_singleton]
    · intro b _ hne
      have hb0 : b.1 = 0 := by have := b.2; simp at this; omega
      exact False.elim (hne (Fin.ext hb0))
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ j0))
  · have hZi : Z i x ∈ spanDistribution Z x := generator_mem_spanDistribution Z i x
    rw [← heta.2.1 x, mem_characteristicDistribution_iff] at hZi
    have heta_Zi : (eta (Fin.last k)).1 x ![Z i x] = 0 := by
      have h0 := hZi (Fin.last k)
      have hidx : (⟨(0 : Fin (k + 2)).1 + (Fin.last k).1, by simp⟩ : Fin (k + 1)) = Fin.last k :=
        Fin.ext (by simp)
      simpa only [tailForms, hidx] using h0
    have hd_apply : (mextDerivₗ I 0 (SmoothForm.ofFunction I_last)).1 x ![Z i x] =
        (mu • eta (Fin.last k)).1 x ![Z i x] := by
      rw [hdI]
    rw [mextDerivₗ_apply, SmoothForm.coe_ofFunction, mextDeriv_ofFunction_apply,
      SmoothForm.smul_contMDiffMap_apply, smul_eq_mul, heta_Zi, mul_zero] at hd_apply
    rw [vfDeriv_apply]
    exact hd_apply

private theorem finset_sum_smoothForm_apply {ι : Type*} {d : ℕ}
    (s : Finset ι) (F : ι → SmoothForm I M ℝ d) (x : M) :
    (∑ a ∈ s, F a).1 x = ∑ a ∈ s, (F a).1 x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, SmoothForm.add_toRoughForm,
        Pi.add_apply, ih]

/-- Steps 3–4 of the integration procedure: pulling back a
$\mathcal{C}^{\infty}$-structure of 1-forms $\langle \omega_1,\ldots,\omega_{k+1}\rangle$ along
a codimension-1 immersion $\iota : N \to M$ of an integral manifold of $\omega_{k+1} = 0$ (so
$\iota^*\omega_{k+1} = 0$) produces a $\mathcal{C}^{\infty}$-structure of 1-forms
$\langle \iota^*\omega_1,\ldots,\iota^*\omega_k\rangle$ for the restricted distribution
$\widetilde{\mathcal{Z}}$. -/
theorem pullback_isCInfStructureOfForms [FiniteDimensional ℝ E]
    {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
    (hdim : Module.finrank ℝ E' + 1 = Module.finrank ℝ E)
    {r k : ℕ} {Z : Fin r → SmoothVF I M} {Z_red : Fin r → SmoothVF I' N}
    (ι : N → M) (hι : ContMDiff I' I ∞ ι)
    (hι_inj : ∀ y : N, Function.Injective (mfderiv I' I ι y))
    (hZ_red : ∀ i : Fin r, ∀ y : N, mfderiv I' I ι y (Z_red i y) = Z i (ι y))
    {eta : Fin (k + 1) → SmoothForm I M ℝ 1}
    (heta : IsCInfStructureOfForms Z eta)
    (hlast : SmoothForm.mpullback ι hι (eta (Fin.last k)) = 0) :
    IsCInfStructureOfForms Z_red
      (fun j : Fin k ↦ SmoothForm.mpullback ι hι (eta j.castSucc)) := by
  let eta_red : Fin k → SmoothForm I' N ℝ 1 :=
    fun j : Fin k ↦ SmoothForm.mpullback ι hι (eta j.castSucc)
  have hrange_eq_ker : ∀ y : N,
      LinearMap.range (mfderiv I' I ι y).toLinearMap =
        LinearMap.ker (SmoothForm.degreeOneEquiv (eta (Fin.last k)) (ι y)).toLinearMap := by
    intro y
    let L : TangentSpace I' y →ₗ[ℝ] TangentSpace I (ι y) := (mfderiv I' I ι y).toLinearMap
    let φ : TangentSpace I (ι y) →ₗ[ℝ] ℝ :=
      (SmoothForm.degreeOneEquiv (eta (Fin.last k)) (ι y)).toLinearMap
    have hle : LinearMap.range L ≤ LinearMap.ker φ := by
      rintro _ ⟨w, rfl⟩
      rw [LinearMap.mem_ker]
      have h0 : (SmoothForm.mpullback ι hι (eta (Fin.last k))).1 y ![w] = 0 := by
        rw [hlast]
        rfl
      rw [SmoothForm.mpullback_apply_one] at h0
      simpa [φ, L, SmoothForm.degreeOneEquiv_apply_apply_vec] using h0
    have hφ_ne : φ ≠ 0 := by
      intro h0
      apply (heta.1 (ι y)).ne_zero (Fin.last k)
      ext u
      have hu : u = ![u 0] := by ext a; fin_cases a; rfl
      rw [hu]
      have hval := congrArg (fun f : TangentSpace I (ι y) →ₗ[ℝ] ℝ ↦ f (u 0)) h0
      simpa [φ, SmoothForm.degreeOneEquiv_apply_apply_vec] using hval
    have hrange_φ : LinearMap.range φ = ⊤ :=
      Submodule.eq_top_of_finrank_eq
        (le_antisymm (Submodule.finrank_le _)
          (by
            have hpos : 0 < Module.finrank ℝ (LinearMap.range φ) := by
              rw [Module.finrank_pos_iff]
              obtain ⟨u, hu⟩ : ∃ u, φ u ≠ 0 := by
                by_contra h
                push Not at h
                exact hφ_ne (LinearMap.ext h)
              exact ⟨⟨φ u, ⟨u, rfl⟩⟩, 0, fun h ↦ hu (congrArg Subtype.val h)⟩
            rw [Module.finrank_self]
            omega))
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [hrange_φ, finrank_top, Module.finrank_self,
      show Module.finrank ℝ (TangentSpace I (ι y)) = Module.finrank ℝ E from rfl] at hrn
    have hker_dim : Module.finrank ℝ (LinearMap.ker φ) + 1 = Module.finrank ℝ E := by
      omega
    have hrange_dim : Module.finrank ℝ (LinearMap.range L) = Module.finrank ℝ E' :=
      LinearMap.finrank_range_of_inj (hι_inj y)
    apply Submodule.eq_of_le_of_finrank_eq hle
    omega
  have hind_red : ∀ y : N, LinearIndependent ℝ (fun j : Fin k ↦ (eta_red j).1 y) := by
    intro y
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hlast_ne : (eta (Fin.last k)).1 (ι y) ≠ 0 := (heta.1 (ι y)).ne_zero (Fin.last k)
    obtain ⟨u, hu⟩ : ∃ u : TangentSpace I (ι y), (eta (Fin.last k)).1 (ι y) ![u] ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hlast_ne
      ext f
      have hf : f = ![f 0] := by ext a; fin_cases a; rfl
      rw [hf]
      exact hall (f 0)
    let c_last : ℝ :=
      -(∑ j : Fin k, c j * (eta j.castSucc).1 (ι y) ![u]) / (eta (Fin.last k)).1 (ι y) ![u]
    let c' : Fin (k + 1) → ℝ := Fin.snoc c c_last
    have hc'_sum : ∑ j : Fin (k + 1), c' j • (eta j).1 (ι y) = 0 := by
      ext f
      have hf : f = ![f 0] := by ext a; fin_cases a; rfl
      rw [hf, ContinuousAlternatingMap.sum_apply, Fin.sum_univ_castSucc]
      simp only [c', Fin.snoc_castSucc, Fin.snoc_last, ContinuousAlternatingMap.smul_apply,
        smul_eq_mul]
      let v : TangentSpace I (ι y) := f 0
      let α : ℝ := (eta (Fin.last k)).1 (ι y) ![v] / (eta (Fin.last k)).1 (ι y) ![u]
      let v₀ : TangentSpace I (ι y) := v - α • u
      have hv₀_ker : v₀ ∈ LinearMap.ker
          (SmoothForm.degreeOneEquiv (eta (Fin.last k)) (ι y)).toLinearMap := by
        rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
          SmoothForm.degreeOneEquiv_apply_apply_vec]
        change (eta (Fin.last k)).1 (ι y) ![v - α • u] = 0
        rw [oneForm_apply_sub, oneForm_apply_smul]
        dsimp [α]
        rw [div_mul_cancel₀ _ hu, sub_self]
      rw [← hrange_eq_ker y, LinearMap.mem_range] at hv₀_ker
      obtain ⟨w, hw⟩ := hv₀_ker
      have hev_w : (∑ j : Fin k, c j • (eta_red j).1 y) ![w] = 0 := by
        rw [hc]
        rfl
      rw [ContinuousAlternatingMap.sum_apply] at hev_w
      have hvec : (fun _ : Fin 1 ↦ (mfderiv I' I ι y) w) = ![v₀] := by
        ext a; fin_cases a; exact hw
      have hcomb_w : ∑ j : Fin k, c j * (eta j.castSucc).1 (ι y) ![v₀] = 0 := by
        simpa [eta_red, SmoothForm.mpullback_apply_one, hvec, ContinuousAlternatingMap.smul_apply,
          smul_eq_mul] using hev_w
      have hv_decomp : v = v₀ + α • u := by simp [v₀]
      have hterm_j : ∀ j : Fin k,
          c j * (eta j.castSucc).1 (ι y) ![v] =
            c j * (eta j.castSucc).1 (ι y) ![v₀] +
              α * (c j * (eta j.castSucc).1 (ι y) ![u]) := by
        intro j
        conv_lhs => rw [hv_decomp]
        rw [oneForm_apply_add, oneForm_apply_smul]
        ring
      have hlast_term : c_last * (eta (Fin.last k)).1 (ι y) ![v] =
          -α * ∑ j : Fin k, c j * (eta j.castSucc).1 (ι y) ![u] := by
        dsimp [c_last, α]
        field_simp [hu]
      rw [Finset.sum_congr rfl fun j _ ↦ hterm_j j, Finset.sum_add_distrib, hcomb_w, zero_add,
        ← Finset.mul_sum, hlast_term]
      change α * ∑ j : Fin k, c j * (eta j.castSucc).1 (ι y) ![u] +
          -α * ∑ j : Fin k, c j * (eta j.castSucc).1 (ι y) ![u] = 0
      ring
    have hzero := Fintype.linearIndependent_iff.mp (heta.1 (ι y)) c' hc'_sum
    intro j
    simpa [c'] using hzero j.castSucc
  have hchar_red : ∀ y : N,
      characteristicDistribution (tailForms eta_red 0) y = spanDistribution Z_red y := by
    intro y
    apply le_antisymm
    · intro w hw
      rw [mem_characteristicDistribution_iff] at hw
      have hLw_char : mfderiv I' I ι y w ∈
          characteristicDistribution (tailForms eta 0) (ι y) := by
        rw [mem_characteristicDistribution_iff]
        intro j
        have hj_eq : (⟨(0 : Fin (k + 2)).1 + j.1, by simpa using j.isLt⟩ : Fin (k + 1)) = j :=
          Fin.ext (by simp)
        dsimp only [tailForms]
        rw [hj_eq]
        refine Fin.lastCases ?_ ?_ j
        · have h0 : (SmoothForm.mpullback ι hι (eta (Fin.last k))).1 y ![w] = 0 := by
            rw [hlast]
            rfl
          rwa [SmoothForm.mpullback_apply_one] at h0
        · intro a
          have ha := hw a
          have ha_idx : (⟨(0 : Fin (k + 1)).1 + a.1, by simp⟩ : Fin k) = a :=
            Fin.ext (by simp)
          dsimp only [tailForms, eta_red] at ha
          rw [ha_idx, SmoothForm.mpullback_apply_one] at ha
          exact ha
      rw [heta.2.1 (ι y), mem_spanDistribution_iff] at hLw_char
      obtain ⟨c, hc⟩ := hLw_char
      have hL_eq : mfderiv I' I ι y (∑ i : Fin r, c i • Z_red i y) = mfderiv I' I ι y w := by
        rw [map_sum]
        calc
          ∑ i : Fin r, mfderiv I' I ι y (c i • Z_red i y)
              = ∑ i : Fin r, c i • Z i (ι y) := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [map_smul, hZ_red i y]
          _ = mfderiv I' I ι y w := hc
      rw [mem_spanDistribution_iff]
      exact ⟨c, hι_inj y hL_eq⟩
    · refine spanDistribution_le_characteristicDistribution _ _ (fun j ↦ ?_) y
      rw [mem_annihilatorForms_iff]
      intro i y'
      have hj_eq : (⟨(0 : Fin (k + 1)).1 + j.1, by
          have := j.isLt
          simp only [Fin.val_zero, Nat.sub_zero] at *
          omega⟩ : Fin k) = j := Fin.ext (by simp)
      dsimp only [tailForms, eta_red]
      rw [hj_eq, SmoothForm.mpullback_apply_one, hZ_red i y']
      have hZi : Z i (ι y') ∈ spanDistribution Z (ι y') :=
        generator_mem_spanDistribution Z i (ι y')
      rw [← heta.2.1 (ι y'), mem_characteristicDistribution_iff] at hZi
      have h0 := hZi j.castSucc
      have hidx : (⟨(0 : Fin (k + 2)).1 + j.castSucc.1, by
          have := j.isLt
          simp only [Fin.val_zero, Nat.sub_zero, zero_add] at *
          omega⟩ : Fin (k + 1)) = j.castSucc :=
        Fin.ext (by simp)
      dsimp only [tailForms] at h0
      rw [hidx] at h0
      exact h0
  refine ⟨hind_red, hchar_red, fun l idx ↦ ?_⟩
  let idx' : Fin ((k + 1) - l.castSucc.1) := ⟨idx.1, by simp; omega⟩
  obtain ⟨theta, htheta⟩ := heta.2.2 l.castSucc idx'
  have hd_eq : mextDerivₗ I 1 (tailForms eta l.castSucc.castSucc idx') =
      ∑ a : Fin ((k + 1) - l.castSucc.1),
        SmoothForm.wedge (theta a) (tailForms eta l.castSucc.castSucc a) := by
    ext x v
    rw [mextDerivₗ_apply, htheta x, finset_sum_smoothForm_apply]
    simp only [SmoothForm.coe_wedge]
    rfl
  have hpb := congrArg (SmoothForm.mpullback ι hι) hd_eq
  rw [← SmoothForm.mextDerivₗ_mpullback, map_sum] at hpb
  have htail_idx : SmoothForm.mpullback ι hι (tailForms eta l.castSucc.castSucc idx') =
      tailForms eta_red l.castSucc idx := by
    simp only [tailForms, eta_red, idx']
    congr 1
  rw [htail_idx] at hpb
  let theta_red : Fin (k - l.1) → SmoothForm I' N ℝ 1 := fun b ↦
    SmoothForm.mpullback ι hι (theta ⟨b.1, by simp; omega⟩)
  refine ⟨theta_red, fun y ↦ ?_⟩
  have hpb_sum : (mextDerivₗ I' 1 (tailForms eta_red l.castSucc idx)) =
      ∑ a : Fin ((k + 1) - l.castSucc.1),
        SmoothForm.wedge (SmoothForm.mpullback ι hι (theta a))
          (SmoothForm.mpullback ι hι (tailForms eta l.castSucc.castSucc a)) := by
    rw [hpb]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    exact SmoothForm.mpullback_wedge ι hι (theta a) (tailForms eta l.castSucc.castSucc a)
  have hpb_y := congrArg (fun φ : SmoothForm I' N ℝ 2 ↦ φ.1 y) hpb_sum
  rw [mextDerivₗ_apply] at hpb_y
  rw [hpb_y]
  have hdim : (k + 1) - l.castSucc.1 = (k - l.1) + 1 := by simp; omega
  have hreindex : ∑ a : Fin ((k + 1) - l.castSucc.1),
      SmoothForm.wedge (SmoothForm.mpullback ι hι (theta a))
        (SmoothForm.mpullback ι hι (tailForms eta l.castSucc.castSucc a)) =
      ∑ a : Fin ((k - l.1) + 1),
        SmoothForm.wedge (SmoothForm.mpullback ι hι (theta (a.cast hdim.symm)))
          (SmoothForm.mpullback ι hι (tailForms eta l.castSucc.castSucc (a.cast hdim.symm))) := by
    refine Finset.sum_bij (fun a _ ↦ a.cast hdim) (fun _ _ ↦ Finset.mem_univ _)
      (fun a₁ a₂ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun b _ ↦ ⟨b.cast hdim.symm, Finset.mem_univ _, by ext; simp⟩)
      (fun a _ ↦ by ext; simp)
  rw [hreindex, Fin.sum_univ_castSucc (n := k - l.1)]
  have hlast_term : SmoothForm.mpullback ι hι
      (tailForms eta l.castSucc.castSucc ((Fin.last (k - l.1)).cast hdim.symm)) = 0 := by
    have hidx_last : (⟨l.castSucc.castSucc.1 + ((Fin.last (k - l.1)).cast hdim.symm).1, by
        simp⟩ : Fin (k + 1)) = Fin.last k :=
      Fin.ext (by simp)
    dsimp only [tailForms]
    rw [hidx_last, hlast]
  rw [hlast_term, map_zero, add_zero, finset_sum_smoothForm_apply]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have h1 : theta_red b = SmoothForm.mpullback ι hι (theta (b.castSucc.cast hdim.symm)) := rfl
  have h2 : tailForms eta_red l.castSucc b =
      SmoothForm.mpullback ι hι
        (tailForms eta l.castSucc.castSucc (b.castSucc.cast hdim.symm)) := by
    simp only [tailForms, eta_red]
    congr 1
  rw [← h1, ← h2, SmoothForm.coe_wedge]

/-- Remark 3.3: if a single 1-form $\omega_1$ forms a $\mathcal{C}^{\infty}$-structure of
1-forms for $\mathcal{Z}_{\mathrm{red}}$, then $\omega_1$ is Frobenius integrable. -/
theorem corankOne_cInfStructureOfForms_frobeniusIntegrable {r : ℕ}
    {Z_red : Fin r → SmoothVF I M} {eta_0 : SmoothForm I M ℝ 1}
    (h : IsCInfStructureOfForms Z_red (fun _ : Fin 1 ↦ eta_0)) :
    IsFrobeniusIntegrableOneForm eta_0 :=
  (isFrobeniusIntegrableOneForm_last h).1

end Section3_3

end Papers.arxiv_2305_07509
