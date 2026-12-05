module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wajid Mannan, "Homotopy types of truncated
   projective resolutions", arXiv:2308.11871, https://arxiv.org/abs/2308.11871, DOI:
   https://doi.org/10.4310/HHA.2007.v9.n2.a16. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_11871.BiproductExactness
public import Papers.arxiv_2308_11871.DiskSplitting

/-!
# Projective Comparison Isomorphism and Categorical Stabilization

This module completes the categorical proof of the projective comparison lemma and stabilization
theorem from Sections 1–2 of W. H. Mannan, *"Homotopy types of truncated projective resolutions"*
(`arXiv:2308.11871`, *Homology, Homotopy and Applications* 9(2), 445–449, 2007):

- `stabilizedComparisonXIso` and `stabilizedFullIso`: inductive projective lifting constructing the
  chain isomorphism `stabilizedFull P Q n ≅ stabilizedFull Q P n` over `𝟙 M`.
- `stabilizeTopHomotopyEquivOfProjective`: explicit `HomotopyEquiv` between
  `stabilizeTopChain P n (Sₙ)` and `stabilizeTopChain Q n (Tₙ)` for two length-`n` truncated
  projective resolutions `(P, ε)` and `(Q, ε')` of `M`, together with forward and backward
  degree-`0` augmentation compatibility theorems (`0 < n` and `n = 0`).

## Main declarations

- `Papers.arxiv_2308_11871.stabilizedComparisonXIso`,
  `Papers.arxiv_2308_11871.stabilizedComparisonXIso_zero_hom_comp`,
  `Papers.arxiv_2308_11871.stabilizedComparisonXIso_zero_inv_comp`,
  `Papers.arxiv_2308_11871.stabilizedComparisonXIso_succ_hom_comp`,
  `Papers.arxiv_2308_11871.stabilizedComparisonXIso_succ_inv_comp`.
- `Papers.arxiv_2308_11871.stabilizedFullIso`,
  `Papers.arxiv_2308_11871.stabilizedFullIso_hom_f_zero_comp`,
  `Papers.arxiv_2308_11871.stabilizedFullIso_inv_f_zero_comp`.
- `Papers.arxiv_2308_11871.stabilizeTopHomotopyEquivOfProjective`,
  `Papers.arxiv_2308_11871.stabilizeTopHomotopyEquivOfProjective_hom_f_zero_comp_of_pos`,
  `Papers.arxiv_2308_11871.stabilizeTopHomotopyEquivOfProjective_inv_f_zero_comp_of_pos`,
  `Papers.arxiv_2308_11871.stabilizeTopHomotopyEquivOfProjective_hom_f_zero_comp_zero`,
  `Papers.arxiv_2308_11871.stabilizeTopHomotopyEquivOfProjective_inv_f_zero_comp_zero`.

## Source correspondence

- `main.tex`:
  - Section 2 Lemma (`lemma`, lines 228–398): `stabilizedComparisonXIso`, `stabilizedFullIso`.
  - Section 1 Theorem (`thm`, lines 102–126) & Section 2 conclusion (lines 401–406):
    `stabilizeTopHomotopyEquivOfProjective`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_11871

open CategoryTheory Category Limits ZeroObject

section ProjectiveLift

variable {C : Type*} [Category* C] [Preadditive C]

private def liftFromProjectiveOfExact {S : ShortComplex C} (hS : S.Exact)
    {P : C} [Projective P] (f : P ⟶ S.X₂) (hf : f ≫ S.g = 0) : P ⟶ S.X₁ := by
  have hs : S.HasHomology := hS.hasHomology
  have hepi : Epi S.toCycles := hS.epi_toCycles
  exact Projective.factorThru (S.liftCycles f hf) S.toCycles

@[reassoc]
private lemma liftFromProjectiveOfExact_comp {S : ShortComplex C} (hS : S.Exact)
    {P : C} [Projective P] (f : P ⟶ S.X₂) (hf : f ≫ S.g = 0) :
    liftFromProjectiveOfExact hS f hf ≫ S.f = f := by
  have hs : S.HasHomology := hS.hasHomology
  dsimp [liftFromProjectiveOfExact]
  rw [← S.toCycles_i, Projective.factorThru_comp_assoc, S.liftCycles_i]

end ProjectiveLift

section ComparisonTarget

variable {C : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C]

private def comparisonTarget (P Q : ChainComplex C ℕ) (M : C) : ℕ → C
  | 0 => M
  | i + 1 => stabilizeAltObj P.X Q.X i ⊞ stabilizeAltObj Q.X P.X i

private def comparisonOut (P Q : ChainComplex C ℕ) {M : C} (ε : P.X 0 ⟶ M) :
    ∀ i : ℕ, stabilizeAltObj P.X Q.X i ⊞ stabilizeAltObj Q.X P.X i ⟶ comparisonTarget P Q M i
  | 0 => biprod.fst ≫ (stabilizeAltObjZeroIso P.X Q.X).hom ≫ ε
  | _ + 1 => biprod.fst ≫ stabilizeAltDiff P Q _

@[reassoc]
private lemma stabilizeAltDiff_comp_comparisonOut (P Q : ChainComplex C ℕ) (n : ℕ) {M : C}
    (ε : P.X 0 ⟶ M) (wP : 0 < n → P.d 1 0 ≫ ε = 0) (i : ℕ) (hi : i < n) :
    stabilizeAltDiff P Q i ≫ comparisonOut P Q ε i = 0 := by
  cases i with
  | zero => exact stabilizeAltDiff_zero_comp_aug P Q ε (wP hi)
  | succ j => exact stabilizeAltDiff_comp_fst_comp_stabilizeAltDiff P Q j

end ComparisonTarget

section ProjectiveComparison

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

private theorem exact_comparisonOut (P Q : ChainComplex C ℕ) (n : ℕ) {M : C}
    (ε : P.X 0 ⟶ M) (wP : 0 < n → P.d 1 0 ≫ ε = 0)
    (hP₀ : ∀ hn : 0 < n, (ShortComplex.mk (P.d 1 0) ε (wP hn)).Exact)
    (hP : ∀ k, 1 ≤ k → k < n → P.ExactAt k) :
    ∀ (i : ℕ) (hi : i < n),
      (ShortComplex.mk (stabilizeAltDiff P Q i) (comparisonOut P Q ε i)
        (stabilizeAltDiff_comp_comparisonOut P Q n ε wP i hi)).Exact
  | 0, hn => exact_stabilizeAltDiff_aug P Q ε (wP hn) (hP₀ hn)
  | j + 1, hj => exact_stabilizeAltDiff_succ P Q j (hP (j + 1) (Nat.succ_pos j) hj)

private def stabilizedComparisonStep (P Q : ChainComplex C ℕ) (n : ℕ) {M : C}
    (ε : P.X 0 ⟶ M) (ε' : Q.X 0 ⟶ M) (hε : Epi ε) (hε' : Epi ε')
    (wP : 0 < n → P.d 1 0 ≫ ε = 0) (wQ : 0 < n → Q.d 1 0 ≫ ε' = 0)
    (hP₀ : ∀ hn : 0 < n, (ShortComplex.mk (P.d 1 0) ε (wP hn)).Exact)
    (hQ₀ : ∀ hn : 0 < n, (ShortComplex.mk (Q.d 1 0) ε' (wQ hn)).Exact)
    (hP : ∀ k, 1 ≤ k → k < n → P.ExactAt k)
    (hQ : ∀ k, 1 ≤ k → k < n → Q.ExactAt k)
    (hPproj : ∀ i ≤ n, Projective (P.X i)) (hQproj : ∀ i ≤ n, Projective (Q.X i)) :
    ∀ (i : ℕ) (_ : i ≤ n),
      Σ' (iso : stabilizeAltObj P.X Q.X i ⊞ stabilizeAltObj Q.X P.X i ≅
          stabilizeAltObj Q.X P.X i ⊞ stabilizeAltObj P.X Q.X i)
        (targetIso : comparisonTarget P Q M i ≅ comparisonTarget Q P M i),
        iso.hom ≫ comparisonOut Q P ε' i = comparisonOut P Q ε i ≫ targetIso.hom ∧
          iso.inv ≫ comparisonOut P Q ε i = comparisonOut Q P ε' i ≫ targetIso.inv
  | 0, h0 =>
    have hp : Projective (P.X 0) := hPproj 0 h0
    have hq : Projective (Q.X 0) := hQproj 0 h0
    let f₀ : stabilizeAltObj P.X Q.X 0 ⟶ stabilizeAltObj Q.X P.X 0 :=
      (stabilizeAltObjZeroIso P.X Q.X).hom ≫
        Projective.factorThru ε ε' ≫
        (stabilizeAltObjZeroIso Q.X P.X).inv
    let g₀ : stabilizeAltObj Q.X P.X 0 ⟶ stabilizeAltObj P.X Q.X 0 :=
      (stabilizeAltObjZeroIso Q.X P.X).hom ≫
        Projective.factorThru ε' ε ≫
        (stabilizeAltObjZeroIso P.X Q.X).inv
    have hf₀ : f₀ ≫ (stabilizeAltObjZeroIso Q.X P.X).hom ≫ ε' =
        (stabilizeAltObjZeroIso P.X Q.X).hom ≫ ε := by
      simp [f₀]
    have hg₀ : g₀ ≫ (stabilizeAltObjZeroIso P.X Q.X).hom ≫ ε =
        (stabilizeAltObjZeroIso Q.X P.X).hom ≫ ε' := by
      simp [g₀]
    ⟨mannanMatrixIso f₀ g₀, Iso.refl M,
      by
        simpa [comparisonOut, comparisonTarget] using
          mannanMatrixIso_hom_comp_fst_comp f₀ g₀
            ((stabilizeAltObjZeroIso Q.X P.X).hom ≫ ε')
            ((stabilizeAltObjZeroIso P.X Q.X).hom ≫ ε) hf₀ hg₀,
      by
        simpa [comparisonOut, comparisonTarget] using
          mannanMatrixIso_inv_comp_fst_comp f₀ g₀
            ((stabilizeAltObjZeroIso Q.X P.X).hom ≫ ε')
            ((stabilizeAltObjZeroIso P.X Q.X).hom ≫ ε) hf₀ hg₀⟩
  | j + 1, hj1 =>
    let hj : j < n := hj1
    let ⟨prevIso, _, prevHom, prevInv⟩ :=
      stabilizedComparisonStep P Q n ε ε' hε hε' wP wQ hP₀ hQ₀ hP hQ hPproj hQproj
        j (Nat.le_of_lt hj)
    have hTj : Projective (stabilizeAltObj P.X Q.X (j + 1)) :=
      projective_stabilizeAltObj (j + 1)
        (fun a ha ↦ hPproj a (ha.trans hj1)) (fun a ha ↦ hQproj a (ha.trans hj1))
    have hSj : Projective (stabilizeAltObj Q.X P.X (j + 1)) :=
      projective_stabilizeAltObj (j + 1)
        (fun a ha ↦ hQproj a (ha.trans hj1)) (fun a ha ↦ hPproj a (ha.trans hj1))
    let hexQ := exact_comparisonOut Q P n ε' wQ hQ₀ hQ j hj
    let hexP := exact_comparisonOut P Q n ε wP hP₀ hP j hj
    have hcompQ : (stabilizeAltDiff P Q j ≫ prevIso.hom) ≫ comparisonOut Q P ε' j = 0 := by
      rw [Category.assoc, prevHom,
        stabilizeAltDiff_comp_comparisonOut_assoc P Q n ε wP j hj, zero_comp]
    have hcompP : (stabilizeAltDiff Q P j ≫ prevIso.inv) ≫ comparisonOut P Q ε j = 0 := by
      rw [Category.assoc, prevInv,
        stabilizeAltDiff_comp_comparisonOut_assoc Q P n ε' wQ j hj, zero_comp]
    let f : stabilizeAltObj P.X Q.X (j + 1) ⟶ stabilizeAltObj Q.X P.X (j + 1) :=
      liftFromProjectiveOfExact hexQ (stabilizeAltDiff P Q j ≫ prevIso.hom) hcompQ
    let g : stabilizeAltObj Q.X P.X (j + 1) ⟶ stabilizeAltObj P.X Q.X (j + 1) :=
      liftFromProjectiveOfExact hexP (stabilizeAltDiff Q P j ≫ prevIso.inv) hcompP
    have hf : f ≫ (stabilizeAltDiff Q P j ≫ prevIso.inv) = stabilizeAltDiff P Q j := by
      have h := liftFromProjectiveOfExact_comp hexQ (stabilizeAltDiff P Q j ≫ prevIso.hom) hcompQ
      rw [← Category.assoc, h, Category.assoc, prevIso.hom_inv_id, Category.comp_id]
    have hg : g ≫ stabilizeAltDiff P Q j = stabilizeAltDiff Q P j ≫ prevIso.inv :=
      liftFromProjectiveOfExact_comp hexP (stabilizeAltDiff Q P j ≫ prevIso.inv) hcompP
    ⟨mannanMatrixIso f g, prevIso,
      by
        have h := mannanMatrixIso_hom_comp_fst_comp f g
          (stabilizeAltDiff Q P j ≫ prevIso.inv) (stabilizeAltDiff P Q j) hf hg
        rw [← Category.assoc, ← Category.assoc, Iso.comp_inv_eq] at h
        simpa [comparisonOut, comparisonTarget, Category.assoc] using h,
      by
        simpa [comparisonOut, comparisonTarget, Category.assoc] using
          mannanMatrixIso_inv_comp_fst_comp f g
            (stabilizeAltDiff Q P j ≫ prevIso.inv) (stabilizeAltDiff P Q j) hf hg⟩

/-- Degreewise comparison isomorphism `T_i ⊞ S_i ≅ S_i ⊞ T_i` for `i ≤ n`, constructed by
inductive projective lifting. -/
def stabilizedComparisonXIso (P Q : ChainComplex C ℕ) (n : ℕ) {M : C}
    (ε : P.X 0 ⟶ M) (ε' : Q.X 0 ⟶ M) (hε : Epi ε) (hε' : Epi ε')
    (wP : 0 < n → P.d 1 0 ≫ ε = 0) (wQ : 0 < n → Q.d 1 0 ≫ ε' = 0)
    (hP₀ : ∀ hn : 0 < n, (ShortComplex.mk (P.d 1 0) ε (wP hn)).Exact)
    (hQ₀ : ∀ hn : 0 < n, (ShortComplex.mk (Q.d 1 0) ε' (wQ hn)).Exact)
    (hP : ∀ k, 1 ≤ k → k < n → P.ExactAt k)
    (hQ : ∀ k, 1 ≤ k → k < n → Q.ExactAt k)
    (hPproj : ∀ i ≤ n, Projective (P.X i)) (hQproj : ∀ i ≤ n, Projective (Q.X i))
    (i : ℕ) (hi : i ≤ n) :
    stabilizeAltObj P.X Q.X i ⊞ stabilizeAltObj Q.X P.X i ≅
      stabilizeAltObj Q.X P.X i ⊞ stabilizeAltObj P.X Q.X i :=
  (stabilizedComparisonStep P Q n ε ε' hε hε' wP wQ hP₀ hQ₀ hP hQ hPproj hQproj i hi).1

/-- Commutativity of the forward degree-`0` comparison isomorphism with the augmentations. -/
@[reassoc]
theorem stabilizedComparisonXIso_zero_hom_comp (P Q : ChainComplex C ℕ) (n : ℕ) {M : C}
    (ε : P.X 0 ⟶ M) (ε' : Q.X 0 ⟶ M) (hε : Epi ε) (hε' : Epi ε')
    (wP : 0 < n → P.d 1 0 ≫ ε = 0) (wQ : 0 < n → Q.d 1 0 ≫ ε' = 0)
    (hP₀ : ∀ hn : 0 < n, (ShortComplex.mk (P.d 1 0) ε (wP hn)).Exact)
    (hQ₀ : ∀ hn : 0 < n, (ShortComplex.mk (Q.d 1 0) ε' (wQ hn)).Exact)
    (hP : ∀ k, 1 ≤ k → k < n → P.ExactAt k)
    (hQ : ∀ k, 1 ≤ k → k < n → Q.ExactAt k)
    (hPproj : ∀ i ≤ n, Projective (P.X i)) (hQproj : ∀ i ≤ n, Projective (Q.X i)) :
    (stabilizedComparisonXIso P Q n ε ε' hε hε' wP wQ hP₀ hQ₀ hP hQ hPproj hQproj 0
        (Nat.zero_le n)).hom ≫
        biprod.fst ≫ (stabilizeAltObjZeroIso Q.X P.X).hom ≫ ε' =
      biprod.fst ≫ (stabilizeAltObjZeroIso P.X Q.X).hom ≫ ε := by
  have h := (stabilizedComparisonStep P Q n ε ε' hε hε' wP wQ hP₀ hQ₀ hP hQ hPproj hQproj 0
    (Nat.zero_le n)).2.2.1
  change (stabilizedComparisonXIso P Q n ε ε' hε hε' wP wQ hP₀ hQ₀ hP hQ hPproj hQproj 0
      (Nat.zero_le n)).hom ≫
      biprod.fst ≫ (stabilizeAltObjZeroIso Q.X P.X).hom ≫ ε' =
    (biprod.fst ≫ (stabilizeAltObjZeroIso P.X Q.X).hom ≫ ε) ≫ 𝟙 M at h
  exact h.trans (Category.comp_id _)

/-- Commutativity of the inverse degree-`0` comparison isomorphism with the augmentations. -/
@[reassoc]
theorem stabilizedComparisonXIso_zero_inv_comp (P Q : ChainComplex C ℕ) (n : ℕ) {M : C}
    (ε : P.X 0 ⟶ M) (ε' : Q.X 0 ⟶ M) (hε : Epi ε) (hε' : Epi ε')
    (wP : 0 < n → P.d 1 0 ≫ ε = 0) (wQ : 0 < n → Q.d 1 0 ≫ ε' = 0)
    (hP₀ : ∀ hn : 0 < n, (ShortComplex.mk (P.d 1 0) ε (wP hn)).Exact)
    (hQ₀ : ∀ hn : 0 < n, (ShortComplex.mk (Q.d 1 0) ε' (wQ hn)).Exact)
    (hP : ∀ k, 1 ≤ k → k < n → P.ExactAt k)
    (hQ : ∀ k, 1 ≤ k → k < n → Q.ExactAt k)
    (hPproj : ∀ i ≤ n, Projective (P.X i)) (hQproj : ∀ i ≤ n, Projective (Q.X i)) :
    (stabilizedComparisonXIso P Q n ε ε' hε hε' wP wQ hP₀ hQ₀ hP hQ hPproj hQproj 0
        (Nat.zero_le n)).inv ≫
        biprod.fst ≫ (stabilizeAltObjZeroIso P.X Q.X).hom ≫ ε =
      biprod.fst ≫ (stabilizeAltObjZeroIso Q.X P.X).hom ≫ ε' := by
  rw [Iso.inv_comp_eq]
  exact (stabilizedComparisonXIso_zero_hom_comp P Q n ε ε' hε hε' wP wQ hP₀ hQ₀ hP hQ hPproj
    hQproj).symm

/-- Commutativity of the forward comparison isomorphism with the stabilized differentials for
`i + 1 ≤ n`. -/
@[reassoc]
theorem stabilizedComparisonXIso_succ_hom_comp (P Q : ChainComplex C ℕ) (n : ℕ) {M : C}
    (ε : P.X 0 ⟶ M) (ε' : Q.X 0 ⟶ M) (hε : Epi ε) (hε' : Epi ε')
    (wP : 0 < n → P.d 1 0 ≫ ε = 0) (wQ : 0 < n → Q.d 1 0 ≫ ε' = 0)
    (hP₀ : ∀ hn : 0 < n, (ShortComplex.mk (P.d 1 0) ε (wP hn)).Exact)
    (hQ₀ : ∀ hn : 0 < n, (ShortComplex.mk (Q.d 1 0) ε' (wQ hn)).Exact)
    (hP : ∀ k, 1 ≤ k → k < n → P.ExactAt k)
    (hQ : ∀ k, 1 ≤ k → k < n → Q.ExactAt k)
    (hPproj : ∀ i ≤ n, Projective (P.X i)) (hQproj : ∀ i ≤ n, Projective (Q.X i))
    {i : ℕ} (hi : i + 1 ≤ n) :
    (stabilizedComparisonXIso P Q n ε ε' hε hε' wP wQ hP₀ hQ₀ hP hQ hPproj hQproj (i + 1) hi).hom ≫
        biprod.fst ≫ stabilizeAltDiff Q P i =
      biprod.fst ≫ stabilizeAltDiff P Q i ≫
        (stabilizedComparisonXIso P Q n ε ε' hε hε' wP wQ hP₀ hQ₀ hP hQ hPproj hQproj i
          (Nat.le_of_lt hi)).hom := by
  have h := (stabilizedComparisonStep P Q n ε ε' hε hε' wP wQ hP₀ hQ₀ hP hQ hPproj hQproj
    (i + 1) hi).2.2.1
  change (stabilizedComparisonXIso P Q n ε ε' hε hε' wP wQ hP₀ hQ₀ hP hQ hPproj hQproj
      (i + 1) hi).hom ≫ biprod.fst ≫ stabilizeAltDiff Q P i =
    (biprod.fst ≫ stabilizeAltDiff P Q i) ≫
      (stabilizedComparisonXIso P Q n ε ε' hε hε' wP wQ hP₀ hQ₀ hP hQ hPproj hQproj i
        (Nat.le_of_lt hi)).hom at h
  rwa [Category.assoc] at h

/-- Commutativity of the inverse comparison isomorphism with the stabilized differentials for
`i + 1 ≤ n`. -/
@[reassoc]
theorem stabilizedComparisonXIso_succ_inv_comp (P Q : ChainComplex C ℕ) (n : ℕ) {M : C}
    (ε : P.X 0 ⟶ M) (ε' : Q.X 0 ⟶ M) (hε : Epi ε) (hε' : Epi ε')
    (wP : 0 < n → P.d 1 0 ≫ ε = 0) (wQ : 0 < n → Q.d 1 0 ≫ ε' = 0)
    (hP₀ : ∀ hn : 0 < n, (ShortComplex.mk (P.d 1 0) ε (wP hn)).Exact)
    (hQ₀ : ∀ hn : 0 < n, (ShortComplex.mk (Q.d 1 0) ε' (wQ hn)).Exact)
    (hP : ∀ k, 1 ≤ k → k < n → P.ExactAt k)
    (hQ : ∀ k, 1 ≤ k → k < n → Q.ExactAt k)
    (hPproj : ∀ i ≤ n, Projective (P.X i)) (hQproj : ∀ i ≤ n, Projective (Q.X i))
    {i : ℕ} (hi : i + 1 ≤ n) :
    (stabilizedComparisonXIso P Q n ε ε' hε hε' wP wQ hP₀ hQ₀ hP hQ hPproj hQproj (i + 1) hi).inv ≫
        biprod.fst ≫ stabilizeAltDiff P Q i =
      biprod.fst ≫ stabilizeAltDiff Q P i ≫
        (stabilizedComparisonXIso P Q n ε ε' hε hε' wP wQ hP₀ hQ₀ hP hQ hPproj hQproj i
          (Nat.le_of_lt hi)).inv := by
  have h := (stabilizedComparisonStep P Q n ε ε' hε hε' wP wQ hP₀ hQ₀ hP hQ hPproj hQproj
    (i + 1) hi).2.2.2
  change (stabilizedComparisonXIso P Q n ε ε' hε hε' wP wQ hP₀ hQ₀ hP hQ hPproj hQproj
      (i + 1) hi).inv ≫ biprod.fst ≫ stabilizeAltDiff P Q i =
    (biprod.fst ≫ stabilizeAltDiff Q P i) ≫
      (stabilizedComparisonXIso P Q n ε ε' hε hε' wP wQ hP₀ hQ₀ hP hQ hPproj hQproj i
        (Nat.le_of_lt hi)).inv at h
  rwa [Category.assoc] at h

/-- Chain isomorphism `stabilizedFull P Q n ≅ stabilizedFull Q P n` between the fully stabilized
truncated complexes of two length-`n` truncated projective resolutions of `M`. -/
def stabilizedFullIso (P Q : ChainComplex C ℕ) (n : ℕ) {M : C}
    (ε : P.X 0 ⟶ M) (ε' : Q.X 0 ⟶ M) (hε : Epi ε) (hε' : Epi ε')
    (wP : 0 < n → P.d 1 0 ≫ ε = 0) (wQ : 0 < n → Q.d 1 0 ≫ ε' = 0)
    (hP₀ : ∀ hn : 0 < n, (ShortComplex.mk (P.d 1 0) ε (wP hn)).Exact)
    (hQ₀ : ∀ hn : 0 < n, (ShortComplex.mk (Q.d 1 0) ε' (wQ hn)).Exact)
    (hP : ∀ k, 1 ≤ k → k < n → P.ExactAt k)
    (hQ : ∀ k, 1 ≤ k → k < n → Q.ExactAt k)
    (hPproj : ∀ i ≤ n, Projective (P.X i)) (hQproj : ∀ i ≤ n, Projective (Q.X i)) :
    stabilizedFull P Q n ≅ stabilizedFull Q P n := by
  refine HomologicalComplex.Hom.isoOfComponents (fun k ↦
    if hk : k ≤ n then
      stabilizedFullXIsoLe P Q n hk ≪≫
        stabilizedComparisonXIso P Q n ε ε' hε hε' wP wQ hP₀ hQ₀ hP hQ hPproj hQproj k hk ≪≫
        (stabilizedFullXIsoLe Q P n hk).symm
    else
      IsZero.iso (isZero_stabilizedFull_X_gt P Q n (Nat.lt_of_not_ge hk))
        (isZero_stabilizedFull_X_gt Q P n (Nat.lt_of_not_ge hk))) ?_
  intro i j hij
  rw [ComplexShape.down_Rel] at hij
  subst hij
  by_cases hjn : j + 1 ≤ n
  · have hjle : j ≤ n := Nat.le_of_lt hjn
    rw [dite_eq_left hjn, dite_eq_left hjle, stabilizedFull_d_le P Q n hjn,
      stabilizedFull_d_le Q P n hjn]
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]
    congr 1
    rw [stabilizedComparisonXIso_succ_hom_comp_assoc P Q n ε ε' hε hε' wP wQ hP₀ hQ₀ hP hQ
      hPproj hQproj hjn]
  · exact (isZero_stabilizedFull_X_gt P Q n (Nat.lt_of_not_ge hjn)).eq_of_src _ _

/-- Commutativity of the forward chain isomorphism `(stabilizedFullIso ...).hom` in degree `0`
with the augmentations `ε` and `ε'`. -/
@[reassoc]
theorem stabilizedFullIso_hom_f_zero_comp (P Q : ChainComplex C ℕ) (n : ℕ) {M : C}
    (ε : P.X 0 ⟶ M) (ε' : Q.X 0 ⟶ M) (hε : Epi ε) (hε' : Epi ε')
    (wP : 0 < n → P.d 1 0 ≫ ε = 0) (wQ : 0 < n → Q.d 1 0 ≫ ε' = 0)
    (hP₀ : ∀ hn : 0 < n, (ShortComplex.mk (P.d 1 0) ε (wP hn)).Exact)
    (hQ₀ : ∀ hn : 0 < n, (ShortComplex.mk (Q.d 1 0) ε' (wQ hn)).Exact)
    (hP : ∀ k, 1 ≤ k → k < n → P.ExactAt k)
    (hQ : ∀ k, 1 ≤ k → k < n → Q.ExactAt k)
    (hPproj : ∀ i ≤ n, Projective (P.X i)) (hQproj : ∀ i ≤ n, Projective (Q.X i)) :
    (stabilizedFullIso P Q n ε ε' hε hε' wP wQ hP₀ hQ₀ hP hQ hPproj hQproj).hom.f 0 ≫
        (stabilizedFullXIsoLe Q P n (Nat.zero_le n)).hom ≫
        biprod.fst ≫ (stabilizeAltObjZeroIso Q.X P.X).hom ≫ ε' =
      (stabilizedFullXIsoLe P Q n (Nat.zero_le n)).hom ≫
        biprod.fst ≫ (stabilizeAltObjZeroIso P.X Q.X).hom ≫ ε := by
  simp only [stabilizedFullIso, HomologicalComplex.Hom.isoOfComponents_hom_f,
    dite_eq_left (Nat.zero_le n), Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]
  rw [stabilizedComparisonXIso_zero_hom_comp]

/-- Commutativity of the inverse chain isomorphism `(stabilizedFullIso ...).inv` in degree `0`
with the augmentations `ε'` and `ε`. -/
@[reassoc]
theorem stabilizedFullIso_inv_f_zero_comp (P Q : ChainComplex C ℕ) (n : ℕ) {M : C}
    (ε : P.X 0 ⟶ M) (ε' : Q.X 0 ⟶ M) (hε : Epi ε) (hε' : Epi ε')
    (wP : 0 < n → P.d 1 0 ≫ ε = 0) (wQ : 0 < n → Q.d 1 0 ≫ ε' = 0)
    (hP₀ : ∀ hn : 0 < n, (ShortComplex.mk (P.d 1 0) ε (wP hn)).Exact)
    (hQ₀ : ∀ hn : 0 < n, (ShortComplex.mk (Q.d 1 0) ε' (wQ hn)).Exact)
    (hP : ∀ k, 1 ≤ k → k < n → P.ExactAt k)
    (hQ : ∀ k, 1 ≤ k → k < n → Q.ExactAt k)
    (hPproj : ∀ i ≤ n, Projective (P.X i)) (hQproj : ∀ i ≤ n, Projective (Q.X i)) :
    (stabilizedFullIso P Q n ε ε' hε hε' wP wQ hP₀ hQ₀ hP hQ hPproj hQproj).inv.f 0 ≫
        (stabilizedFullXIsoLe P Q n (Nat.zero_le n)).hom ≫
        biprod.fst ≫ (stabilizeAltObjZeroIso P.X Q.X).hom ≫ ε =
      (stabilizedFullXIsoLe Q P n (Nat.zero_le n)).hom ≫
        biprod.fst ≫ (stabilizeAltObjZeroIso Q.X P.X).hom ≫ ε' := by
  simp only [stabilizedFullIso, HomologicalComplex.Hom.isoOfComponents_inv_f,
    dite_eq_left (Nat.zero_le n), Iso.trans_inv, Iso.symm_inv, Category.assoc, Iso.inv_hom_id_assoc]
  rw [stabilizedComparisonXIso_zero_inv_comp]

/-- Categorical projective stabilization theorem: given two length-`n` truncated projective
resolutions `(P, ε)` and `(Q, ε')` of `M`, their top-stabilized truncated chain complexes
`stabilizeTopChain P n (Sₙ)` and `stabilizeTopChain Q n (Tₙ)` are chain homotopy equivalent. -/
def stabilizeTopHomotopyEquivOfProjective (P Q : ChainComplex C ℕ) (n : ℕ) {M : C}
    (ε : P.X 0 ⟶ M) (ε' : Q.X 0 ⟶ M) (hε : Epi ε) (hε' : Epi ε')
    (wP : 0 < n → P.d 1 0 ≫ ε = 0) (wQ : 0 < n → Q.d 1 0 ≫ ε' = 0)
    (hP₀ : ∀ hn : 0 < n, (ShortComplex.mk (P.d 1 0) ε (wP hn)).Exact)
    (hQ₀ : ∀ hn : 0 < n, (ShortComplex.mk (Q.d 1 0) ε' (wQ hn)).Exact)
    (hP : ∀ k, 1 ≤ k → k < n → P.ExactAt k)
    (hQ : ∀ k, 1 ≤ k → k < n → Q.ExactAt k)
    (hPproj : ∀ i ≤ n, Projective (P.X i)) (hQproj : ∀ i ≤ n, Projective (Q.X i)) :
    HomotopyEquiv (stabilizeTopChain P n (stabilizeAltObj Q.X P.X n))
      (stabilizeTopChain Q n (stabilizeAltObj P.X Q.X n)) :=
  ((stabilizeTopHomotopyEquivStabilizedFull P Q n).trans
    (HomotopyEquiv.ofIso
      (stabilizedFullIso P Q n ε ε' hε hε' wP wQ hP₀ hQ₀ hP hQ hPproj hQproj))).trans
    (stabilizeTopHomotopyEquivStabilizedFull Q P n).symm

/-- Forward degree-`0` augmentation compatibility for
`stabilizeTopHomotopyEquivOfProjective` when `0 < n`. -/
@[reassoc]
theorem stabilizeTopHomotopyEquivOfProjective_hom_f_zero_comp_of_pos
    (P Q : ChainComplex C ℕ) {n : ℕ} (hn : 0 < n) {M : C}
    (ε : P.X 0 ⟶ M) (ε' : Q.X 0 ⟶ M) (hε : Epi ε) (hε' : Epi ε')
    (wP : 0 < n → P.d 1 0 ≫ ε = 0) (wQ : 0 < n → Q.d 1 0 ≫ ε' = 0)
    (hP₀ : ∀ hn' : 0 < n, (ShortComplex.mk (P.d 1 0) ε (wP hn')).Exact)
    (hQ₀ : ∀ hn' : 0 < n, (ShortComplex.mk (Q.d 1 0) ε' (wQ hn')).Exact)
    (hP : ∀ k, 1 ≤ k → k < n → P.ExactAt k)
    (hQ : ∀ k, 1 ≤ k → k < n → Q.ExactAt k)
    (hPproj : ∀ i ≤ n, Projective (P.X i)) (hQproj : ∀ i ≤ n, Projective (Q.X i)) :
    (stabilizeTopHomotopyEquivOfProjective P Q n ε ε' hε hε' wP wQ hP₀ hQ₀ hP hQ hPproj
        hQproj).hom.f 0 ≫
        (stabilizeTopChainXIsoLt Q n (stabilizeAltObj P.X Q.X n) hn).hom ≫ ε' =
      (stabilizeTopChainXIsoLt P n (stabilizeAltObj Q.X P.X n) hn).hom ≫ ε := by
  rw [stabilizeTopHomotopyEquivOfProjective, HomotopyEquiv.trans_hom, HomotopyEquiv.trans_hom,
    HomologicalComplex.comp_f, HomologicalComplex.comp_f]
  have hm : (HomotopyEquiv.ofIso
      (stabilizedFullIso P Q n ε ε' hε hε' wP wQ hP₀ hQ₀ hP hQ hPproj hQproj)).hom =
      (stabilizedFullIso P Q n ε ε' hε hε' wP wQ hP₀ hQ₀ hP hQ hPproj hQproj).hom := rfl
  have hsymm : (stabilizeTopHomotopyEquivStabilizedFull Q P n).symm.hom =
      (stabilizeTopHomotopyEquivStabilizedFull Q P n).inv := rfl
  rw [hm, hsymm, Category.assoc, Category.assoc,
    stabilizeTopHomotopyEquivStabilizedFull_inv_f_zero_comp_of_pos Q P hn ε',
    stabilizedFullIso_hom_f_zero_comp,
    stabilizeTopHomotopyEquivStabilizedFull_hom_f_zero_comp_of_pos P Q hn ε]

/-- Backward degree-`0` augmentation compatibility for
`stabilizeTopHomotopyEquivOfProjective` when `0 < n`. -/
@[reassoc]
theorem stabilizeTopHomotopyEquivOfProjective_inv_f_zero_comp_of_pos
    (P Q : ChainComplex C ℕ) {n : ℕ} (hn : 0 < n) {M : C}
    (ε : P.X 0 ⟶ M) (ε' : Q.X 0 ⟶ M) (hε : Epi ε) (hε' : Epi ε')
    (wP : 0 < n → P.d 1 0 ≫ ε = 0) (wQ : 0 < n → Q.d 1 0 ≫ ε' = 0)
    (hP₀ : ∀ hn' : 0 < n, (ShortComplex.mk (P.d 1 0) ε (wP hn')).Exact)
    (hQ₀ : ∀ hn' : 0 < n, (ShortComplex.mk (Q.d 1 0) ε' (wQ hn')).Exact)
    (hP : ∀ k, 1 ≤ k → k < n → P.ExactAt k)
    (hQ : ∀ k, 1 ≤ k → k < n → Q.ExactAt k)
    (hPproj : ∀ i ≤ n, Projective (P.X i)) (hQproj : ∀ i ≤ n, Projective (Q.X i)) :
    (stabilizeTopHomotopyEquivOfProjective P Q n ε ε' hε hε' wP wQ hP₀ hQ₀ hP hQ hPproj
        hQproj).inv.f 0 ≫
        (stabilizeTopChainXIsoLt P n (stabilizeAltObj Q.X P.X n) hn).hom ≫ ε =
      (stabilizeTopChainXIsoLt Q n (stabilizeAltObj P.X Q.X n) hn).hom ≫ ε' := by
  rw [stabilizeTopHomotopyEquivOfProjective, HomotopyEquiv.trans_inv, HomotopyEquiv.trans_inv,
    HomologicalComplex.comp_f, HomologicalComplex.comp_f]
  have hm : (HomotopyEquiv.ofIso
      (stabilizedFullIso P Q n ε ε' hε hε' wP wQ hP₀ hQ₀ hP hQ hPproj hQproj)).inv =
      (stabilizedFullIso P Q n ε ε' hε hε' wP wQ hP₀ hQ₀ hP hQ hPproj hQproj).inv := rfl
  have hsymm : (stabilizeTopHomotopyEquivStabilizedFull Q P n).symm.inv =
      (stabilizeTopHomotopyEquivStabilizedFull Q P n).hom := rfl
  rw [hm, hsymm, Category.assoc, Category.assoc,
    stabilizeTopHomotopyEquivStabilizedFull_inv_f_zero_comp_of_pos P Q hn ε,
    stabilizedFullIso_inv_f_zero_comp]
  exact stabilizeTopHomotopyEquivStabilizedFull_hom_f_zero_comp_of_pos Q P hn ε'

/-- Forward degree-`0` augmentation compatibility for
`stabilizeTopHomotopyEquivOfProjective` at truncation length `n = 0`. -/
@[reassoc]
theorem stabilizeTopHomotopyEquivOfProjective_hom_f_zero_comp_zero
    (P Q : ChainComplex C ℕ) {M : C}
    (ε : P.X 0 ⟶ M) (ε' : Q.X 0 ⟶ M) (hε : Epi ε) (hε' : Epi ε')
    (wP : 0 < 0 → P.d 1 0 ≫ ε = 0) (wQ : 0 < 0 → Q.d 1 0 ≫ ε' = 0)
    (hP₀ : ∀ hn' : 0 < 0, (ShortComplex.mk (P.d 1 0) ε (wP hn')).Exact)
    (hQ₀ : ∀ hn' : 0 < 0, (ShortComplex.mk (Q.d 1 0) ε' (wQ hn')).Exact)
    (hP : ∀ k, 1 ≤ k → k < 0 → P.ExactAt k)
    (hQ : ∀ k, 1 ≤ k → k < 0 → Q.ExactAt k)
    (hPproj : ∀ i ≤ 0, Projective (P.X i)) (hQproj : ∀ i ≤ 0, Projective (Q.X i)) :
    (stabilizeTopHomotopyEquivOfProjective P Q 0 ε ε' hε hε' wP wQ hP₀ hQ₀ hP hQ hPproj
        hQproj).hom.f 0 ≫
        (stabilizeTopChainXIsoEq Q 0 (stabilizeAltObj P.X Q.X 0)).hom ≫ biprod.fst ≫ ε' =
      (stabilizeTopChainXIsoEq P 0 (stabilizeAltObj Q.X P.X 0)).hom ≫ biprod.fst ≫ ε := by
  rw [stabilizeTopHomotopyEquivOfProjective, HomotopyEquiv.trans_hom, HomotopyEquiv.trans_hom,
    HomologicalComplex.comp_f, HomologicalComplex.comp_f]
  have hm : (HomotopyEquiv.ofIso
      (stabilizedFullIso P Q 0 ε ε' hε hε' wP wQ hP₀ hQ₀ hP hQ hPproj hQproj)).hom =
      (stabilizedFullIso P Q 0 ε ε' hε hε' wP wQ hP₀ hQ₀ hP hQ hPproj hQproj).hom := rfl
  have hsymm : (stabilizeTopHomotopyEquivStabilizedFull Q P 0).symm.hom =
      (stabilizeTopHomotopyEquivStabilizedFull Q P 0).inv := rfl
  rw [hm, hsymm, Category.assoc, Category.assoc,
    stabilizeTopHomotopyEquivStabilizedFull_inv_f_zero_comp_zero Q P ε',
    stabilizedFullIso_hom_f_zero_comp,
    stabilizeTopHomotopyEquivStabilizedFull_hom_f_zero_comp_zero P Q ε]

/-- Backward degree-`0` augmentation compatibility for
`stabilizeTopHomotopyEquivOfProjective` at truncation length `n = 0`. -/
@[reassoc]
theorem stabilizeTopHomotopyEquivOfProjective_inv_f_zero_comp_zero
    (P Q : ChainComplex C ℕ) {M : C}
    (ε : P.X 0 ⟶ M) (ε' : Q.X 0 ⟶ M) (hε : Epi ε) (hε' : Epi ε')
    (wP : 0 < 0 → P.d 1 0 ≫ ε = 0) (wQ : 0 < 0 → Q.d 1 0 ≫ ε' = 0)
    (hP₀ : ∀ hn' : 0 < 0, (ShortComplex.mk (P.d 1 0) ε (wP hn')).Exact)
    (hQ₀ : ∀ hn' : 0 < 0, (ShortComplex.mk (Q.d 1 0) ε' (wQ hn')).Exact)
    (hP : ∀ k, 1 ≤ k → k < 0 → P.ExactAt k)
    (hQ : ∀ k, 1 ≤ k → k < 0 → Q.ExactAt k)
    (hPproj : ∀ i ≤ 0, Projective (P.X i)) (hQproj : ∀ i ≤ 0, Projective (Q.X i)) :
    (stabilizeTopHomotopyEquivOfProjective P Q 0 ε ε' hε hε' wP wQ hP₀ hQ₀ hP hQ hPproj
        hQproj).inv.f 0 ≫
        (stabilizeTopChainXIsoEq P 0 (stabilizeAltObj Q.X P.X 0)).hom ≫ biprod.fst ≫ ε =
      (stabilizeTopChainXIsoEq Q 0 (stabilizeAltObj P.X Q.X 0)).hom ≫ biprod.fst ≫ ε' := by
  rw [stabilizeTopHomotopyEquivOfProjective, HomotopyEquiv.trans_inv, HomotopyEquiv.trans_inv,
    HomologicalComplex.comp_f, HomologicalComplex.comp_f]
  have hm : (HomotopyEquiv.ofIso
      (stabilizedFullIso P Q 0 ε ε' hε hε' wP wQ hP₀ hQ₀ hP hQ hPproj hQproj)).inv =
      (stabilizedFullIso P Q 0 ε ε' hε hε' wP wQ hP₀ hQ₀ hP hQ hPproj hQproj).inv := rfl
  have hsymm : (stabilizeTopHomotopyEquivStabilizedFull Q P 0).symm.inv =
      (stabilizeTopHomotopyEquivStabilizedFull Q P 0).hom := rfl
  rw [hm, hsymm, Category.assoc, Category.assoc,
    stabilizeTopHomotopyEquivStabilizedFull_inv_f_zero_comp_zero P Q ε,
    stabilizedFullIso_inv_f_zero_comp]
  exact stabilizeTopHomotopyEquivStabilizedFull_hom_f_zero_comp_zero Q P ε'

end ProjectiveComparison

end Papers.arxiv_2308_11871
