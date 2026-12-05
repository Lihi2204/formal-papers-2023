module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caelan Atamanchuk, Luc Devroye, Massimo
   Vicenzo, "An Algorithm to Recover Shredded Random Matrices", arXiv:2310.16715,
   https://arxiv.org/abs/2310.16715, DOI: https://doi.org/10.1137/23m1615784. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2310_16715.Defs

/-!
# Reconstruction Algorithm Structures: Weight Windows, Signatures, and Step-Two Permutations

Core deterministic definitions and invariants for the shredded-matrix reconstruction algorithm of
Atamanchuk, Devroye, and Vicenzo (*"An Algorithm to Recover Shredded Random Matrices"*,
`arXiv:2310.16715`): column-weight buckets $\mathcal{P}_k$, position sub-weight vectors $S_j$,
row signatures $T_j$, step-one termination, and exact step-two candidate permutation counts.

## Main declarations

* `Papers.arxiv_2310_16715.weightWindowLen`, `Papers.arxiv_2310_16715.weightWindowVal`,
  `Papers.arxiv_2310_16715.weightWindow`: column-weight window
  $[\lfloor np \rfloor, \lfloor np \rfloor + \lfloor \sqrt{np} \rfloor]$.
* `Papers.arxiv_2310_16715.colWeightBucket`, `Papers.arxiv_2310_16715.colPosWeight`,
  `Papers.arxiv_2310_16715.colPosWeightClass`, `Papers.arxiv_2310_16715.posSubWeight`,
  `Papers.arxiv_2310_16715.rowSigEntry`, `Papers.arxiv_2310_16715.posSubWeightVec`,
  `Papers.arxiv_2310_16715.rowSignature`: buckets $\mathcal{P}_k$, position classes $I_k$,
  sub-weight vectors $S_j$, and signatures $T_j$.
* `Papers.arxiv_2310_16715.signatureCompatiblePerms`,
  `Papers.arxiv_2310_16715.stepTwoPermCount`,
  `Papers.arxiv_2310_16715.card_signatureCompatiblePerms_eq_stepTwoPermCount`,
  `Papers.arxiv_2310_16715.TerminatesAtStepOne`,
  `Papers.arxiv_2310_16715.isUniquelyReconstructible_of_terminatesAtStepOne`:
  step-two search count $\prod_v (x_v)!$ and step-one termination sufficiency.

## Source correspondence

* `main.tex` (`arXiv:2310.16715`), Section 3 ("The Reconstruction
  Algorithm"), Subsections 3.1 ("Part One") and 3.2 ("Part Two"): all declarations above.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_16715

open scoped Nat

/-! ### Sub-weight buckets, signatures, step-one termination, and step-two permutation count -/

/-- The number of integer weights in the column-weight window
`[⌊n * p⌋₊, ⌊n * p⌋₊ + ⌊√(n * p)⌋₊]`. -/
noncomputable def weightWindowLen (n : ℕ) (p : ℝ) : ℕ := ⌊Real.sqrt ((n : ℝ) * p)⌋₊ + 1

/-- Definitional unfolding of `weightWindowLen`. -/
lemma weightWindowLen_def (n : ℕ) (p : ℝ) :
    weightWindowLen n p = ⌊Real.sqrt ((n : ℝ) * p)⌋₊ + 1 := by rfl

/-- The column-weight window is always nonempty. -/
lemma weightWindowLen_pos (n : ℕ) (p : ℝ) : 0 < weightWindowLen n p := by
  rw [weightWindowLen_def]; exact Nat.succ_pos _

/-- The `t`-th integer weight `⌊n * p⌋₊ + t` in the column-weight window. -/
noncomputable def weightWindowVal (n : ℕ) (p : ℝ) (t : Fin (weightWindowLen n p)) : ℕ :=
  ⌊(n : ℝ) * p⌋₊ + t.val

/-- Definitional unfolding of `weightWindowVal`. -/
lemma weightWindowVal_def (n : ℕ) (p : ℝ) (t : Fin (weightWindowLen n p)) :
    weightWindowVal n p t = ⌊(n : ℝ) * p⌋₊ + t.val := by rfl

/-- The finite set of column weights `[⌊n * p⌋₊, ⌊n * p⌋₊ + ⌊√(n * p)⌋₊]` inspected by the
reconstruction algorithm. -/
noncomputable def weightWindow (n : ℕ) (p : ℝ) : Finset ℕ :=
  Finset.Icc ⌊(n : ℝ) * p⌋₊ (⌊(n : ℝ) * p⌋₊ + ⌊Real.sqrt ((n : ℝ) * p)⌋₊)

/-- Definitional unfolding of `weightWindow`. -/
lemma weightWindow_def (n : ℕ) (p : ℝ) :
    weightWindow n p =
      Finset.Icc ⌊(n : ℝ) * p⌋₊ (⌊(n : ℝ) * p⌋₊ + ⌊Real.sqrt ((n : ℝ) * p)⌋₊) := by rfl

/-- Membership characterization for `weightWindow`. -/
lemma mem_weightWindow_iff (n : ℕ) (p : ℝ) (k : ℕ) :
    k ∈ weightWindow n p ↔
      ⌊(n : ℝ) * p⌋₊ ≤ k ∧ k ≤ ⌊(n : ℝ) * p⌋₊ + ⌊Real.sqrt ((n : ℝ) * p)⌋₊ := by
  rw [weightWindow_def, Finset.mem_Icc]

/-- The cardinality of `weightWindow n p` equals `weightWindowLen n p`. -/
lemma weightWindow_card (n : ℕ) (p : ℝ) : (weightWindow n p).card = weightWindowLen n p := by
  rw [weightWindow_def, weightWindowLen_def, Nat.card_Icc]; omega

/-- Every indexed entry `weightWindowVal n p t` belongs to `weightWindow n p`. -/
lemma weightWindowVal_mem_weightWindow (n : ℕ) (p : ℝ) (t : Fin (weightWindowLen n p)) :
    weightWindowVal n p t ∈ weightWindow n p := by
  rw [mem_weightWindow_iff, weightWindowVal_def]
  have ht : t.val ≤ ⌊Real.sqrt ((n : ℝ) * p)⌋₊ := by
    have hlt : t.val < ⌊Real.sqrt ((n : ℝ) * p)⌋₊ + 1 := t.isLt
    omega
  omega

/-- The bucket `𝒫_k` of indices `i` whose shredded column `γ i` has Hamming weight `k`. -/
def colWeightBucket {n : ℕ} (γ : Fin n → Fin n → Fin 2) (k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ binaryWeight (γ i) = k

/-- Definitional unfolding of `colWeightBucket`. -/
lemma colWeightBucket_def {n : ℕ} (γ : Fin n → Fin n → Fin 2) (k : ℕ) :
    colWeightBucket γ k = Finset.univ.filter fun i ↦ binaryWeight (γ i) = k := by rfl

@[simp] lemma mem_colWeightBucket_iff {n : ℕ} (γ : Fin n → Fin n → Fin 2) (k : ℕ) (i : Fin n) :
    i ∈ colWeightBucket γ k ↔ binaryWeight (γ i) = k := by simp [colWeightBucket_def]

/-- The column weight at position `i` computed directly from a collection of shredded rows `ρ`. -/
def colPosWeight {n : ℕ} (ρ : Fin n → Fin n → Fin 2) (i : Fin n) : ℕ :=
  ∑ r : Fin n, (ρ r i).val

/-- Definitional unfolding of `colPosWeight`. -/
lemma colPosWeight_def {n : ℕ} (ρ : Fin n → Fin n → Fin 2) (i : Fin n) :
    colPosWeight ρ i = ∑ r : Fin n, (ρ r i).val := by rfl

/-- The set `I_k` of column positions `i` whose column weight computed from `ρ` equals `k`. -/
def colPosWeightClass {n : ℕ} (ρ : Fin n → Fin n → Fin 2) (k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ colPosWeight ρ i = k

/-- Definitional unfolding of `colPosWeightClass`. -/
lemma colPosWeightClass_def {n : ℕ} (ρ : Fin n → Fin n → Fin 2) (k : ℕ) :
    colPosWeightClass ρ k = Finset.univ.filter fun i ↦ colPosWeight ρ i = k := by rfl

@[simp] lemma mem_colPosWeightClass_iff {n : ℕ} (ρ : Fin n → Fin n → Fin 2) (k : ℕ) (i : Fin n) :
    i ∈ colPosWeightClass ρ k ↔ colPosWeight ρ i = k := by simp [colPosWeightClass_def]

/-- The position sub-weight `s_{j,k}` of row position `j` across shredded columns of weight `k`. -/
def posSubWeight {n : ℕ} (γ : Fin n → Fin n → Fin 2) (j : Fin n) (k : ℕ) : ℕ :=
  ∑ i ∈ colWeightBucket γ k, (γ i j).val

/-- Definitional unfolding of `posSubWeight`. -/
lemma posSubWeight_def {n : ℕ} (γ : Fin n → Fin n → Fin 2) (j : Fin n) (k : ℕ) :
    posSubWeight γ j k = ∑ i ∈ colWeightBucket γ k, (γ i j).val := by rfl

/-- The row signature entry `t_{j,k}`: the sub-weight of shredded row `ρ j` on the column
positions `I_k` of weight `k`. -/
def rowSigEntry {n : ℕ} (ρ : Fin n → Fin n → Fin 2) (j : Fin n) (k : ℕ) : ℕ :=
  binarySubWeight (colPosWeightClass ρ k) (ρ j)

/-- Definitional unfolding of `rowSigEntry`. -/
lemma rowSigEntry_def {n : ℕ} (ρ : Fin n → Fin n → Fin 2) (j : Fin n) (k : ℕ) :
    rowSigEntry ρ j k = binarySubWeight (colPosWeightClass ρ k) (ρ j) := by rfl

/-- The position sub-weight vector `S_j = (s_{j,k})_{k ∈ weightWindow n p}` computed from
shredded columns `γ`. -/
noncomputable def posSubWeightVec (n : ℕ) (p : ℝ) (γ : Fin n → Fin n → Fin 2) (j : Fin n) :
    Fin (weightWindowLen n p) → ℕ :=
  fun t ↦ posSubWeight γ j (weightWindowVal n p t)

@[simp] lemma posSubWeightVec_apply (n : ℕ) (p : ℝ) (γ : Fin n → Fin n → Fin 2) (j : Fin n)
    (t : Fin (weightWindowLen n p)) :
    posSubWeightVec n p γ j t = posSubWeight γ j (weightWindowVal n p t) := by rfl

/-- The signature vector `T_j = (t_{j,k})_{k ∈ weightWindow n p}` of shredded row `ρ j`. -/
noncomputable def rowSignature (n : ℕ) (p : ℝ) (ρ : Fin n → Fin n → Fin 2) (j : Fin n) :
    Fin (weightWindowLen n p) → ℕ :=
  fun t ↦ rowSigEntry ρ j (weightWindowVal n p t)

@[simp] lemma rowSignature_apply (n : ℕ) (p : ℝ) (ρ : Fin n → Fin n → Fin 2) (j : Fin n)
    (t : Fin (weightWindowLen n p)) :
    rowSignature n p ρ j t = rowSigEntry ρ j (weightWindowVal n p t) := by rfl

/-- The column weight at position `c` computed from any row permutation `ρ` of `M` equals the
Hamming weight of column `c` of `M`. -/
theorem colPosWeight_eq_binaryWeight_colVec {n : ℕ} {M : Matrix (Fin n) (Fin n) (Fin 2)}
    {ρ : Fin n → Fin n → Fin 2} {σ : Equiv.Perm (Fin n)}
    (hρ : ∀ i, ρ (σ i) = rowVec M i) (c : Fin n) :
    colPosWeight ρ c = binaryWeight (colVec M c) := by
  rw [colPosWeight_def, binaryWeight_def, ← Equiv.sum_comp σ (fun r ↦ (ρ r c).val)]
  exact Finset.sum_congr rfl fun r _ ↦ by simpa using congrArg Fin.val (congrFun (hρ r) c)

/-- For any valid reconstruction `(σ, τ)` of `(ρ, γ)`, the signature entry of row `σ j` at weight
`k` matches the position sub-weight `s_{j,k}` computed from `γ`. -/
theorem rowSigEntry_eq_posSubWeight {n : ℕ} {ρ γ : Fin n → Fin n → Fin 2}
    {σ τ : Equiv.Perm (Fin n)} (hvalid : IsValidReconstruction ρ γ σ τ) (j : Fin n) (k : ℕ) :
    rowSigEntry ρ (σ j) k = posSubWeight γ j k := by
  rw [isValidReconstruction_iff] at hvalid
  have hcol : ∀ c : Fin n, colPosWeight ρ c = binaryWeight (γ (τ c)) := fun c ↦ by
    rw [colPosWeight_def, binaryWeight_def, ← Equiv.sum_comp σ (fun r ↦ (ρ r c).val)]
    exact Finset.sum_congr rfl fun r _ ↦ congrArg Fin.val (hvalid r c)
  rw [rowSigEntry_def, binarySubWeight_def, posSubWeight_def, colPosWeightClass_def,
    colWeightBucket_def, Finset.sum_filter, Finset.sum_filter,
    ← Equiv.sum_comp τ (fun i ↦ if binaryWeight (γ i) = k then (γ i j).val else 0)]
  exact Finset.sum_congr rfl fun c _ ↦ by rw [hcol c, hvalid j c]

/-- For any valid reconstruction `(σ, τ)` of `(ρ, γ)`, the signature of row `σ j` equals the
position sub-weight vector `S_j`. -/
theorem rowSignature_eq_posSubWeightVec {n : ℕ} (p : ℝ) {ρ γ : Fin n → Fin n → Fin 2}
    {σ τ : Equiv.Perm (Fin n)} (hvalid : IsValidReconstruction ρ γ σ τ) (j : Fin n) :
    rowSignature n p ρ (σ j) = posSubWeightVec n p γ j :=
  funext fun t ↦ rowSigEntry_eq_posSubWeight hvalid j (weightWindowVal n p t)

/-- Position sub-weights depend only on the unordered multiset of columns and are invariant under
column shredding permutations. -/
theorem posSubWeight_eq_of_perm {n : ℕ} {M : Matrix (Fin n) (Fin n) (Fin 2)}
    {γ : Fin n → Fin n → Fin 2} {τ : Equiv.Perm (Fin n)}
    (hγ : ∀ j, γ (τ j) = colVec M j) (i : Fin n) (k : ℕ) :
    posSubWeight γ i k = posSubWeight (colVec M) i k := by
  rw [posSubWeight_def, posSubWeight_def, colWeightBucket_def, colWeightBucket_def,
    Finset.sum_filter, Finset.sum_filter,
    ← Equiv.sum_comp τ (fun c ↦ if binaryWeight (γ c) = k then (γ c i).val else 0)]
  exact Finset.sum_congr rfl fun c _ ↦ by rw [hγ c]

/-- Position sub-weight vectors depend only on the underlying matrix `M` and are invariant under
column shredding permutations. -/
theorem posSubWeightVec_eq_of_perm {n : ℕ} (p : ℝ) {M : Matrix (Fin n) (Fin n) (Fin 2)}
    {γ : Fin n → Fin n → Fin 2} {τ : Equiv.Perm (Fin n)}
    (hγ : ∀ j, γ (τ j) = colVec M j) :
    posSubWeightVec n p γ = posSubWeightVec n p (colVec M) :=
  funext fun i ↦ funext fun t ↦ posSubWeight_eq_of_perm hγ i (weightWindowVal n p t)

/-- For any shredding `(ρ, γ)` of `M`, the multiset of row signatures `{T_j}` equals the multiset
of position sub-weight vectors `{S_j}`. -/
theorem rowSignatureMultiset_eq_posSubWeightVecMultiset {n : ℕ} (p : ℝ)
    {M : Matrix (Fin n) (Fin n) (Fin 2)} {ρ γ : Fin n → Fin n → Fin 2}
    (hshred : IsShreddingOf M ρ γ) :
    Finset.univ.val.map (rowSignature n p ρ) = Finset.univ.val.map (posSubWeightVec n p γ) := by
  rcases (isShreddingOf_iff M ρ γ).mp hshred with ⟨σ₀, τ₀, hρ, hγ⟩
  have hvalid₀ : IsValidReconstruction ρ γ σ₀ τ₀ := by
    rw [isValidReconstruction_iff]; intro i j
    rw [congrFun (hρ i) j, congrFun (hγ j) i, rowVec_apply, colVec_apply]
  have hfun : posSubWeightVec n p γ = rowSignature n p ρ ∘ σ₀ :=
    funext fun j ↦ (rowSignature_eq_posSubWeightVec p hvalid₀ j).symm
  rw [hfun, multiset_map_comp_perm]

/-- The finite set of row permutations `σ` compatible with the row signatures and position
sub-weight vectors produced in step one of the reconstruction algorithm. -/
noncomputable def signatureCompatiblePerms (n : ℕ) (p : ℝ) (ρ γ : Fin n → Fin n → Fin 2) :
    Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun σ ↦ ∀ j, rowSignature n p ρ (σ j) = posSubWeightVec n p γ j

/-- Definitional unfolding of `signatureCompatiblePerms`. -/
lemma signatureCompatiblePerms_def (n : ℕ) (p : ℝ) (ρ γ : Fin n → Fin n → Fin 2) :
    signatureCompatiblePerms n p ρ γ =
      Finset.univ.filter fun σ ↦ ∀ j, rowSignature n p ρ (σ j) = posSubWeightVec n p γ j := by
  rfl

@[simp] lemma mem_signatureCompatiblePerms_iff (n : ℕ) (p : ℝ) (ρ γ : Fin n → Fin n → Fin 2)
    (σ : Equiv.Perm (Fin n)) :
    σ ∈ signatureCompatiblePerms n p ρ γ ↔
      ∀ j, rowSignature n p ρ (σ j) = posSubWeightVec n p γ j := by
  simp [signatureCompatiblePerms_def]

/-- Every valid reconstruction pair `(σ, τ)` has `σ` in `signatureCompatiblePerms n p ρ γ`. -/
theorem mem_signatureCompatiblePerms_of_isValidReconstruction {n : ℕ} (p : ℝ)
    {ρ γ : Fin n → Fin n → Fin 2} {σ τ : Equiv.Perm (Fin n)}
    (hvalid : IsValidReconstruction ρ γ σ τ) :
    σ ∈ signatureCompatiblePerms n p ρ γ :=
  (mem_signatureCompatiblePerms_iff n p ρ γ σ).mpr (rowSignature_eq_posSubWeightVec p hvalid)

/-- The number `∏_v (x_v)!` of signature-compatible row permutations examined in step two of the
reconstruction algorithm, where `x_v` is the multiplicity of each distinct position sub-weight
vector `v`. -/
noncomputable def stepTwoPermCount (n : ℕ) (p : ℝ) (M : Matrix (Fin n) (Fin n) (Fin 2)) : ℕ :=
  ∏ v ∈ Finset.univ.image (posSubWeightVec n p (colVec M)),
    ((Finset.univ.filter fun j ↦ posSubWeightVec n p (colVec M) j = v).card)!

/-- Definitional unfolding of `stepTwoPermCount`. -/
lemma stepTwoPermCount_def (n : ℕ) (p : ℝ) (M : Matrix (Fin n) (Fin n) (Fin 2)) :
    stepTwoPermCount n p M =
      ∏ v ∈ Finset.univ.image (posSubWeightVec n p (colVec M)),
        ((Finset.univ.filter fun j ↦ posSubWeightVec n p (colVec M) j = v).card)! := by rfl

private lemma fiber_perm_val_congr {n : ℕ} {α : Type*} {f : Fin n → α} {s : Finset α}
    (g : (v : ↥s) → Equiv.Perm {j : Fin n // f j = v.1})
    {v₁ v₂ : ↥s} (hv : v₁ = v₂) {a : {j : Fin n // f j = v₁.1}} {b : {j : Fin n // f j = v₂.1}}
    (hab : a.1 = b.1) : (g v₁ a).1 = (g v₂ b).1 := by
  subst hv; rw [Subtype.ext hab]

private lemma card_perm_filter_comp_eq {n : ℕ} {α : Type*} [DecidableEq α] (f : Fin n → α) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ ∀ j, f (σ j) = f j).card =
      ∏ v ∈ Finset.univ.image f, ((Finset.univ.filter fun j ↦ f j = v).card)! := by
  let img := Finset.univ.image f
  let mkV (j : Fin n) : ↥img := ⟨f j, Finset.mem_image_of_mem f (Finset.mem_univ j)⟩
  let e : {σ : Equiv.Perm (Fin n) // ∀ j, f (σ j) = f j} ≃
      ((v : ↥img) → Equiv.Perm {j : Fin n // f j = v.1}) :=
    { toFun := fun ⟨σ, hσ⟩ v ↦
        { toFun := fun ⟨j, hj⟩ ↦ ⟨σ j, by rw [hσ, hj]⟩
          invFun := fun ⟨j, hj⟩ ↦
            ⟨σ.symm j, by rw [← hσ (σ.symm j), σ.apply_symm_apply, hj]⟩
          left_inv := fun ⟨j, _⟩ ↦ Subtype.ext (σ.symm_apply_apply j)
          right_inv := fun ⟨j, _⟩ ↦ Subtype.ext (σ.apply_symm_apply j) }
      invFun := fun g ↦
        ⟨{ toFun := fun j ↦ (g (mkV j) ⟨j, rfl⟩).1
           invFun := fun j ↦ ((g (mkV j)).symm ⟨j, rfl⟩).1
           left_inv := fun j ↦ by
             set x := g (mkV j) ⟨j, rfl⟩
             have h := fiber_perm_val_congr (fun v ↦ (g v).symm)
               (Subtype.ext x.2 : mkV x.1 = mkV j) (a := ⟨x.1, rfl⟩) (b := x) rfl
             exact h.trans (congrArg Subtype.val ((g (mkV j)).symm_apply_apply ⟨j, rfl⟩))
           right_inv := fun j ↦ by
             set x := (g (mkV j)).symm ⟨j, rfl⟩
             have h := fiber_perm_val_congr g
               (Subtype.ext x.2 : mkV x.1 = mkV j) (a := ⟨x.1, rfl⟩) (b := x) rfl
             exact h.trans (congrArg Subtype.val ((g (mkV j)).apply_symm_apply ⟨j, rfl⟩)) },
          fun j ↦ (g (mkV j) ⟨j, rfl⟩).2⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (Equiv.ext fun _ ↦ rfl)
      right_inv := fun g ↦ funext fun v ↦ Equiv.ext fun ⟨j, hj⟩ ↦
        Subtype.ext (fiber_perm_val_congr g (Subtype.ext hj : mkV j = v)
          (a := ⟨j, rfl⟩) (b := ⟨j, hj⟩) rfl) }
  calc (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ ∀ j, f (σ j) = f j).card
      = Fintype.card {σ : Equiv.Perm (Fin n) // ∀ j, f (σ j) = f j} :=
        (Fintype.card_subtype fun σ : Equiv.Perm (Fin n) ↦ ∀ j, f (σ j) = f j).symm
    _ = Fintype.card ((v : ↥img) → Equiv.Perm {j : Fin n // f j = v.1}) := Fintype.card_congr e
    _ = ∏ v : ↥img, Fintype.card (Equiv.Perm {j : Fin n // f j = v.1}) := Fintype.card_pi
    _ = ∏ v ∈ img, ((Finset.univ.filter fun j ↦ f j = v).card)! := by
        simp_rw [Fintype.card_perm, Fintype.card_subtype]
        exact Finset.prod_coe_sort img (fun v ↦ ((Finset.univ.filter fun j ↦ f j = v).card)!)

/-- For any shredding `(ρ, γ)` of `M`, the number of signature-compatible row permutations equals
`stepTwoPermCount n p M`. -/
theorem card_signatureCompatiblePerms_eq_stepTwoPermCount {n : ℕ} (p : ℝ)
    {M : Matrix (Fin n) (Fin n) (Fin 2)} {ρ γ : Fin n → Fin n → Fin 2}
    (hshred : IsShreddingOf M ρ γ) :
    (signatureCompatiblePerms n p ρ γ).card = stepTwoPermCount n p M := by
  rcases (isShreddingOf_iff M ρ γ).mp hshred with ⟨σ₀, τ₀, hρ, hγ⟩
  have hvalid₀ : IsValidReconstruction ρ γ σ₀ τ₀ := by
    rw [isValidReconstruction_iff]; intro i j
    rw [congrFun (hρ i) j, congrFun (hγ j) i, rowVec_apply, colVec_apply]
  have hγvec : posSubWeightVec n p γ = posSubWeightVec n p (colVec M) :=
    posSubWeightVec_eq_of_perm p hγ
  have hsig₀ : ∀ j, rowSignature n p ρ (σ₀ j) = posSubWeightVec n p (colVec M) j := fun j ↦ by
    rw [rowSignature_eq_posSubWeightVec p hvalid₀, hγvec]
  rw [stepTwoPermCount_def, ← card_perm_filter_comp_eq (posSubWeightVec n p (colVec M))]
  refine Finset.card_bij (fun σ _ ↦ σ₀⁻¹ * σ) ?_ (fun _ _ _ _ h ↦ mul_left_cancel h) ?_
  · intro σ hσ
    rw [mem_signatureCompatiblePerms_iff] at hσ
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ ?_⟩
    rw [← hsig₀ ((σ₀⁻¹ * σ) j)]
    simpa [Equiv.Perm.mul_apply, hγvec] using hσ j
  · intro π hπ
    refine ⟨σ₀ * π, ?_, by simp⟩
    rw [mem_signatureCompatiblePerms_iff]
    intro j
    rw [hγvec, Equiv.Perm.mul_apply, hsig₀ (π j)]
    exact (Finset.mem_filter.mp hπ).2 j

/-- There is always at least one signature-compatible permutation (the true row ordering). -/
theorem one_le_stepTwoPermCount (n : ℕ) (p : ℝ) (M : Matrix (Fin n) (Fin n) (Fin 2)) :
    1 ≤ stepTwoPermCount n p M := by
  rw [stepTwoPermCount_def]
  exact Finset.one_le_prod fun _ _ ↦ Nat.factorial_pos _

/-- The number of step-two candidate row permutations is at most `n!`. -/
theorem stepTwoPermCount_le_factorial (n : ℕ) (p : ℝ) (M : Matrix (Fin n) (Fin n) (Fin 2)) :
    stepTwoPermCount n p M ≤ n ! := by
  rw [← card_signatureCompatiblePerms_eq_stepTwoPermCount p (isShreddingOf_self M)]
  calc (signatureCompatiblePerms n p (rowVec M) (colVec M)).card
      ≤ (Finset.univ : Finset (Equiv.Perm (Fin n))).card :=
        Finset.card_le_card (Finset.subset_univ _)
    _ = n ! := by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

private lemma swap_ne_one_alg {n : ℕ} {i j : Fin n} (hne : i ≠ j) :
    Equiv.swap i j ≠ (1 : Equiv.Perm (Fin n)) := fun h ↦ by
  have := DFunLike.congr_fun h i; simp [hne.symm] at this

/-- There is a unique signature-compatible row permutation if and only if the position sub-weight
vectors `S_j` are pairwise distinct. -/
theorem stepTwoPermCount_eq_one_iff (n : ℕ) (p : ℝ) (M : Matrix (Fin n) (Fin n) (Fin 2)) :
    stepTwoPermCount n p M = 1 ↔ Function.Injective (posSubWeightVec n p (colVec M)) := by
  let f := posSubWeightVec n p (colVec M)
  rw [stepTwoPermCount_def, ← card_perm_filter_comp_eq f]
  constructor
  · intro hcard i j hij
    by_contra hne
    have hne' : i ≠ j := hne
    have h1 : (1 : Equiv.Perm (Fin n)) ∈
        Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ ∀ k, f (σ k) = f k := by simp
    have h2 : Equiv.swap i j ∈
        Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ ∀ k, f (σ k) = f k := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k ↦ ?_⟩
      by_cases hki : k = i
      · subst hki; simpa using hij.symm
      · by_cases hkj : k = j
        · subst hkj; simpa using hij
        · simp [Equiv.swap_apply_of_ne_of_ne hki hkj]
    have hpair : ({1, Equiv.swap i j} : Finset (Equiv.Perm (Fin n))) ⊆
        Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ ∀ k, f (σ k) = f k := by
      intro σ hσ
      rcases Finset.mem_insert.mp hσ with rfl | hσ'
      · exact h1
      · exact Finset.mem_singleton.mp hσ' ▸ h2
    have hle : 2 ≤ (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ ∀ k, f (σ k) = f k).card := by
      simpa [Finset.card_pair (swap_ne_one_alg hne').symm] using Finset.card_le_card hpair
    omega
  · intro hinj
    have hfilt : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ ∀ k, f (σ k) = f k) = {1} := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hσ ↦ Equiv.Perm.ext fun k ↦ hinj (hσ k), fun h ↦ by subst h; intro; rfl⟩
    rw [hfilt, Finset.card_singleton]

/-- If all position sub-weight vectors coincide, then every row permutation is signature-compatible
and `stepTwoPermCount n p M = n!`. -/
theorem stepTwoPermCount_eq_factorial_of_const {n : ℕ} {p : ℝ}
    {M : Matrix (Fin n) (Fin n) (Fin 2)}
    (hconst : ∀ i j, posSubWeightVec n p (colVec M) i = posSubWeightVec n p (colVec M) j) :
    stepTwoPermCount n p M = n ! := by
  rw [stepTwoPermCount_def, ← card_perm_filter_comp_eq (posSubWeightVec n p (colVec M))]
  have hfilt : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
      ∀ j, posSubWeightVec n p (colVec M) (σ j) = posSubWeightVec n p (colVec M) j) =
      Finset.univ := Finset.filter_eq_self.mpr fun σ _ j ↦ hconst (σ j) j
  rw [hfilt, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

/-- If no column of `M` has Hamming weight inside `weightWindow n p`, then all position
sub-weight vectors vanish identically and `stepTwoPermCount n p M = n!`. -/
theorem stepTwoPermCount_eq_factorial_of_empty_window {n : ℕ} {p : ℝ}
    {M : Matrix (Fin n) (Fin n) (Fin 2)}
    (hempty : ∀ c : Fin n, binaryWeight (colVec M c) ∉ weightWindow n p) :
    stepTwoPermCount n p M = n ! := by
  refine stepTwoPermCount_eq_factorial_of_const fun i j ↦ funext fun t ↦ ?_
  have hbucket : colWeightBucket (colVec M) (weightWindowVal n p t) = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun c hc ↦
      hempty c ((mem_colWeightBucket_iff _ _ _).mp hc ▸ weightWindowVal_mem_weightWindow n p t)
  simp [posSubWeightVec_apply, posSubWeight_def, hbucket]

/-- Step one of the reconstruction algorithm terminates directly (without entering step two) if
and only if all position sub-weight vectors `S_j` are pairwise distinct and all columns of `M` are
pairwise distinct. -/
def TerminatesAtStepOne (n : ℕ) (p : ℝ) (M : Matrix (Fin n) (Fin n) (Fin 2)) : Prop :=
  Function.Injective (posSubWeightVec n p (colVec M)) ∧ Function.Injective (colVec M)

/-- Equivalence characterization of `TerminatesAtStepOne`. -/
lemma terminatesAtStepOne_iff (n : ℕ) (p : ℝ) (M : Matrix (Fin n) (Fin n) (Fin 2)) :
    TerminatesAtStepOne n p M ↔
      Function.Injective (posSubWeightVec n p (colVec M)) ∧ Function.Injective (colVec M) := by
  rfl

/-- Any matrix on which step one of the reconstruction algorithm terminates is uniquely
reconstructible. -/
theorem isUniquelyReconstructible_of_terminatesAtStepOne {n : ℕ} {p : ℝ}
    {M : Matrix (Fin n) (Fin n) (Fin 2)} (h : TerminatesAtStepOne n p M) :
    IsUniquelyReconstructible M := by
  rw [terminatesAtStepOne_iff] at h
  rcases h with ⟨hinjS, hinjC⟩
  by_contra hnot
  rw [not_isUniquelyReconstructible_iff] at hnot
  rcases hnot with ⟨σ, τ, hne, hstab⟩
  have hvalid : IsValidReconstruction (rowVec M) (colVec M) σ τ⁻¹ := by
    rw [isValidReconstruction_iff]; intro i j
    simpa [permuteRowsCols_apply, rowVec_apply, colVec_apply] using
      congrFun (congrFun hstab i) (τ⁻¹ j)
  have hself : IsValidReconstruction (rowVec M) (colVec M) 1 1 := by
    rw [isValidReconstruction_iff]; intro i j; rw [rowVec_apply, colVec_apply]; rfl
  have hσ : σ = 1 := Equiv.Perm.ext fun j ↦ hinjS <| by
    have h1 := rowSignature_eq_posSubWeightVec p hvalid j
    have h2 := rowSignature_eq_posSubWeightVec p hself (σ j)
    simpa using h2.symm.trans h1
  have hτ : τ = 1 := Equiv.Perm.ext fun j ↦ hinjC <| funext fun i ↦ by
    simpa [hσ, permuteRowsCols_apply, colVec_apply] using congrFun (congrFun hstab i) j
  exact hne (Prod.ext hσ hτ)

end Papers.arxiv_2310_16715
