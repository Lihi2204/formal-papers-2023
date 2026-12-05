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

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Data.Fintype.Pi
public import Papers.arxiv_2310_16715.AlgorithmDefs

/-!
# Explicit Two-Step Reconstruction Algorithm and Completeness

Explicit formalization of Part One and Part Two of the reconstruction algorithm of Atamanchuk,
Devroye, and Vicenzo (*"An Algorithm to Recover Shredded Random Matrices"*, `arXiv:2310.16715`),
together with exact characterizations of Part One termination (`TerminatesAtStepOne`), the
column-symmetry subgroup `S_{I₁} × ... × S_{I_m}` on nontrivial equal-column index classes, and
soundness/completeness of the full output set of valid reconstruction pairs.

## Main declarations

* `Papers.arxiv_2310_16715.partOneReconstruct`,
  `Papers.arxiv_2310_16715.partOneReconstruct_isSome_iff`,
  `Papers.arxiv_2310_16715.partOneReconstruct_eq_some_iff`: Part One reconstruction and its
  exact equivalence with `TerminatesAtStepOne`.
* `Papers.arxiv_2310_16715.colSymmGroup`,
  `Papers.arxiv_2310_16715.nontrivialColEquivClasses`,
  `Papers.arxiv_2310_16715.colSymmGroupEquivPi`: subgroup of column permutations preserving
  all columns of `M` and its isomorphism with `∏ k, Equiv.Perm I_k`.
* `Papers.arxiv_2310_16715.StepTwoTriple`, `Papers.arxiv_2310_16715.partTwoTriples`,
  `Papers.arxiv_2310_16715.partTwoReconstruct`,
  `Papers.arxiv_2310_16715.partTwoReconstruct_iff_isValidReconstruction`,
  `Papers.arxiv_2310_16715.reconstructAll`,
  `Papers.arxiv_2310_16715.reconstructAll_iff_isValidReconstruction`: Part Two triple
  generation and complete enumeration of all valid reconstruction pairs.

## Source correspondence

* `main.tex` (`arXiv:2310.16715`), Section 3 ("The Reconstruction
  Algorithm"), Subsections 3.1 ("Part One") and 3.2 ("Part Two"): all declarations above.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_16715

open scoped Nat

private lemma swap_ne_one_rec {n : ℕ} {i j : Fin n} (hne : i ≠ j) :
    Equiv.swap i j ≠ (1 : Equiv.Perm (Fin n)) := fun h ↦ by
  have := DFunLike.congr_fun h i; simp [hne.symm] at this

/-- Part one of the reconstruction algorithm: if there is a unique signature-compatible row
permutation `σ` and a unique column permutation `τ` matching `reconstructedMatrix ρ σ` to `γ`,
return `some (σ, τ)`; otherwise return `none` to proceed to part two. -/
noncomputable def partOneReconstruct (n : ℕ) (p : ℝ) (ρ γ : Fin n → Fin n → Fin 2) :
    Option (Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :=
  let perms := signatureCompatiblePerms n p ρ γ
  if hσ : perms.card = 1 then
    let σ := (Finset.card_eq_one.mp hσ).choose
    let taus := Finset.univ.filter fun τ ↦ IsValidReconstruction ρ γ σ τ
    if hτ : taus.card = 1 then
      some (σ, (Finset.card_eq_one.mp hτ).choose)
    else none
  else none

/-- Characterization of `partOneReconstruct n p ρ γ = some (σ, τ)` purely in terms of singleton
row-permutation and column-permutation candidate sets. -/
lemma partOneReconstruct_eq_some_iff_card {n : ℕ} (p : ℝ) (ρ γ : Fin n → Fin n → Fin 2)
    (σ τ : Equiv.Perm (Fin n)) :
    partOneReconstruct n p ρ γ = some (σ, τ) ↔
      signatureCompatiblePerms n p ρ γ = {σ} ∧
        (Finset.univ.filter fun τ' ↦ IsValidReconstruction ρ γ σ τ') = {τ} := by
  dsimp only [partOneReconstruct]
  split_ifs with hσ hτ
  · have hσ_spec : signatureCompatiblePerms n p ρ γ = {(Finset.card_eq_one.mp hσ).choose} :=
      (Finset.card_eq_one.mp hσ).choose_spec
    have hτ_spec :
        (Finset.univ.filter fun τ' ↦ IsValidReconstruction ρ γ
          (Finset.card_eq_one.mp hσ).choose τ') =
          {(Finset.card_eq_one.mp hτ).choose} :=
      (Finset.card_eq_one.mp hτ).choose_spec
    simp only [Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨hσ_spec, hτ_spec⟩
    · rintro ⟨h1, h2⟩
      have heq1 : (Finset.card_eq_one.mp hσ).choose = σ :=
        Finset.singleton_injective (hσ_spec.symm.trans h1)
      subst heq1
      have heq2 : (Finset.card_eq_one.mp hτ).choose = τ :=
        Finset.singleton_injective (hτ_spec.symm.trans h2)
      exact ⟨rfl, heq2⟩
  · simp only [false_iff, not_and]
    intro h1 h2
    have heq1 : (Finset.card_eq_one.mp hσ).choose = σ :=
      Finset.singleton_injective ((Finset.card_eq_one.mp hσ).choose_spec.symm.trans h1)
    apply hτ; rw [heq1, h2, Finset.card_singleton]
  · simp only [false_iff, not_and]
    intro h1 _; apply hσ; rw [h1, Finset.card_singleton]

/-- For any shredding `(ρ, γ)` of `M`, `partOneReconstruct n p ρ γ` succeeds if and only if
`TerminatesAtStepOne n p M`. -/
theorem partOneReconstruct_isSome_iff {n : ℕ} (p : ℝ)
    {M : Matrix (Fin n) (Fin n) (Fin 2)} {ρ γ : Fin n → Fin n → Fin 2}
    (hshred : IsShreddingOf M ρ γ) :
    (partOneReconstruct n p ρ γ).isSome ↔ TerminatesAtStepOne n p M := by
  rcases (isShreddingOf_iff M ρ γ).mp hshred with ⟨σ₀, τ₀, hρ, hγ⟩
  have hvalid₀ : IsValidReconstruction ρ γ σ₀ τ₀ := by
    rw [isValidReconstruction_iff]; intro i j
    rw [congrFun (hρ i) j, congrFun (hγ j) i, rowVec_apply, colVec_apply]
  have hmem₀ : σ₀ ∈ signatureCompatiblePerms n p ρ γ :=
    mem_signatureCompatiblePerms_of_isValidReconstruction p hvalid₀
  have hcard_eq : (signatureCompatiblePerms n p ρ γ).card = stepTwoPermCount n p M :=
    card_signatureCompatiblePerms_eq_stepTwoPermCount p
      ((isShreddingOf_iff M ρ γ).mpr ⟨σ₀, τ₀, hρ, hγ⟩)
  rw [terminatesAtStepOne_iff, ← stepTwoPermCount_eq_one_iff, ← hcard_eq]
  constructor
  · intro hsome
    rcases Option.isSome_iff_exists.mp hsome with ⟨⟨σ, τ⟩, hEq⟩
    have ⟨hσs, hτs⟩ := (partOneReconstruct_eq_some_iff_card p ρ γ σ τ).mp hEq
    have hmem₁ : σ₀ ∈ ({σ} : Finset (Equiv.Perm (Fin n))) := hσs ▸ hmem₀
    have hσeq : σ = σ₀ := (Finset.mem_singleton.mp hmem₁).symm
    subst hσeq
    refine ⟨by rw [hσs, Finset.card_singleton], fun j₁ j₂ hj ↦ ?_⟩
    have hτ₀ : τ₀ ∈ Finset.univ.filter fun τ' ↦ IsValidReconstruction ρ γ σ τ' :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvalid₀⟩
    have hswap : τ₀ * Equiv.swap j₁ j₂ ∈
        Finset.univ.filter fun τ' ↦ IsValidReconstruction ρ γ σ τ' := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [isValidReconstruction_iff]; intro i j
      have hM : colVec M j₁ i = colVec M j₂ i := congrFun hj i
      rw [colVec_apply, colVec_apply] at hM
      have h1 : ρ (σ i) j = M i j := by simpa [rowVec_apply] using congrFun (hρ i) j
      have h2 : γ ((τ₀ * Equiv.swap j₁ j₂) j) i = M i (Equiv.swap j₁ j₂ j) := by
        rw [Equiv.Perm.mul_apply]; simpa [colVec_apply] using congrFun (hγ (Equiv.swap j₁ j₂ j)) i
      rw [h1, h2]
      by_cases hj1 : j = j₁
      · subst hj1; simp [hM]
      · by_cases hj2 : j = j₂
        · subst hj2; simp [hM]
        · simp [Equiv.swap_apply_of_ne_of_ne hj1 hj2]
    have h1 : τ₀ = τ := Finset.mem_singleton.mp (hτs ▸ hτ₀)
    have h2 : τ₀ * Equiv.swap j₁ j₂ = τ := Finset.mem_singleton.mp (hτs ▸ hswap)
    have hsw1 : Equiv.swap j₁ j₂ = 1 := mul_left_cancel (h2.trans h1.symm)
    by_contra hne; exact swap_ne_one_rec hne hsw1
  · rintro ⟨hσc, hinjC⟩
    have hσ_eq : signatureCompatiblePerms n p ρ γ = {σ₀} := by
      rcases Finset.card_eq_one.mp hσc with ⟨σ', hσ'⟩
      have heq : σ₀ = σ' := Finset.mem_singleton.mp (hσ' ▸ hmem₀)
      exact heq ▸ hσ'
    have hτ_eq : (Finset.univ.filter fun τ' ↦ IsValidReconstruction ρ γ σ₀ τ') = {τ₀} := by
      ext τ'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun hv ↦ Equiv.Perm.ext fun j ↦ ?_, fun h ↦ h ▸ hvalid₀⟩
      have hτeq : τ₀⁻¹ (τ' j) = j := hinjC <| funext fun i ↦ by
        rw [isValidReconstruction_iff] at hv
        have h1 : M i (τ₀⁻¹ (τ' j)) = γ (τ' j) i := by
          simpa [colVec_apply] using (congrFun (hγ (τ₀⁻¹ (τ' j))) i).symm
        have h2 : ρ (σ₀ i) j = M i j := by simpa [rowVec_apply] using congrFun (hρ i) j
        simp only [colVec_apply]
        exact h1.trans ((hv i j).symm.trans h2)
      simpa using congrArg τ₀ hτeq
    have hsome := (partOneReconstruct_eq_some_iff_card p ρ γ σ₀ τ₀).mpr ⟨hσ_eq, hτ_eq⟩
    rw [hsome]; rfl

/-- Whenever `partOneReconstruct n p ρ γ = some (σ, τ)` on a shredding of `M`, `(σ, τ)` is the
unique valid reconstruction. -/
theorem partOneReconstruct_eq_some_iff {n : ℕ} (p : ℝ)
    {M : Matrix (Fin n) (Fin n) (Fin 2)} {ρ γ : Fin n → Fin n → Fin 2}
    (hshred : IsShreddingOf M ρ γ) (σ τ : Equiv.Perm (Fin n)) :
    partOneReconstruct n p ρ γ = some (σ, τ) ↔
      TerminatesAtStepOne n p M ∧ IsValidReconstruction ρ γ σ τ := by
  constructor
  · intro h
    have hsome : (partOneReconstruct n p ρ γ).isSome := by rw [h]; rfl
    have hterm := (partOneReconstruct_isSome_iff p hshred).mp hsome
    have ⟨_, hτs⟩ := (partOneReconstruct_eq_some_iff_card p ρ γ σ τ).mp h
    have hmem : τ ∈ Finset.univ.filter fun τ' ↦ IsValidReconstruction ρ γ σ τ' := by
      rw [hτs]; exact Finset.mem_singleton_self τ
    exact ⟨hterm, (Finset.mem_filter.mp hmem).2⟩
  · rintro ⟨hterm, hvalid⟩
    have hsome := (partOneReconstruct_isSome_iff p hshred).mpr hterm
    rcases Option.isSome_iff_exists.mp hsome with ⟨⟨σ', τ'⟩, hEq⟩
    have ⟨_, hτs⟩ := (partOneReconstruct_eq_some_iff_card p ρ γ σ' τ').mp hEq
    have hvalid' : IsValidReconstruction ρ γ σ' τ' :=
      (Finset.mem_filter.mp (hτs ▸ Finset.mem_singleton_self τ')).2
    have hrecon := isUniquelyReconstructible_of_terminatesAtStepOne hterm
    have hpair : (σ', τ') = (σ, τ) :=
      ((isUniquelyReconstructible_iff M).mp hrecon ρ γ hshred).unique hvalid' hvalid
    exact hpair ▸ hEq

/-- The subgroup of column permutations preserving every column vector of `M`
(corresponding to the direct product `S_{I_1} × ... × S_{I_m}` of symmetric groups on equal
column classes). -/
def colSymmGroup {n : ℕ} (M : Matrix (Fin n) (Fin n) (Fin 2)) :
    Subgroup (Equiv.Perm (Fin n)) where
  carrier := {π : Equiv.Perm (Fin n) | ∀ j, colVec M (π j) = colVec M j}
  mul_mem' {π₁ π₂} h1 h2 j := by rw [Equiv.Perm.mul_apply]; exact (h1 (π₂ j)).trans (h2 j)
  one_mem' _ := rfl
  inv_mem' {π} h j := by simpa using (h (π⁻¹ j)).symm

@[simp] lemma mem_colSymmGroup_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) (Fin 2))
    (π : Equiv.Perm (Fin n)) :
    π ∈ colSymmGroup M ↔ ∀ j, colVec M (π j) = colVec M j := by rfl

/-- The decidable `Finset` of permutations in `colSymmGroup M`. -/
def colSymmFinset {n : ℕ} (M : Matrix (Fin n) (Fin n) (Fin 2)) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun π ↦ ∀ j, colVec M (π j) = colVec M j

@[simp] lemma mem_colSymmFinset_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) (Fin 2))
    (π : Equiv.Perm (Fin n)) :
    π ∈ colSymmFinset M ↔ π ∈ colSymmGroup M := by
  simp [colSymmFinset, mem_colSymmGroup_iff]

/-- The nontrivial equivalence classes `I_1, ..., I_m` (of cardinality `> 1`) of column positions
having equal column vectors in `M`. -/
def nontrivialColEquivClasses {n : ℕ} (M : Matrix (Fin n) (Fin n) (Fin 2)) :
    Finset (Finset (Fin n)) :=
  (Finset.univ.image fun v : Fin n → Fin 2 ↦ Finset.univ.filter fun j ↦ colVec M j = v).filter
    fun I ↦ 1 < I.card

/-- Definitional unfolding of `nontrivialColEquivClasses`. -/
lemma nontrivialColEquivClasses_def {n : ℕ} (M : Matrix (Fin n) (Fin n) (Fin 2)) :
    nontrivialColEquivClasses M =
      (Finset.univ.image fun v : Fin n → Fin 2 ↦
        Finset.univ.filter fun j ↦ colVec M j = v).filter fun I ↦ 1 < I.card := by rfl

private lemma colSymm_mem_class_of_mem {n : ℕ} {M : Matrix (Fin n) (Fin n) (Fin 2)}
    (π : colSymmGroup M) (I : ↥(nontrivialColEquivClasses M)) (j : ↥I.1) :
    π.1 j.1 ∈ I.1 := by
  have hmem : I.1 ∈ Finset.univ.image
      (fun v : Fin n → Fin 2 ↦ Finset.univ.filter fun c ↦ colVec M c = v) ∧ 1 < I.1.card := by
    simpa only [nontrivialColEquivClasses_def, Finset.mem_filter] using I.2
  rcases Finset.mem_image.mp hmem.1 with ⟨v, _, hv⟩
  have hjI : j.1 ∈ Finset.univ.filter fun c ↦ colVec M c = v := hv.symm ▸ j.2
  have hjv : colVec M j.1 = v := (Finset.mem_filter.mp hjI).2
  have hmemV : π.1 j.1 ∈ Finset.univ.filter fun c ↦ colVec M c = v :=
    Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ((mem_colSymmGroup_iff M π.1).mp π.2 j.1).trans hjv⟩
  exact Eq.mp (congrArg (fun S : Finset (Fin n) ↦ π.1 j.1 ∈ S) hv) hmemV

private lemma colSymm_inv_mem_class_of_mem {n : ℕ} {M : Matrix (Fin n) (Fin n) (Fin 2)}
    (π : colSymmGroup M) (I : ↥(nontrivialColEquivClasses M)) (j : ↥I.1) :
    π.1⁻¹ j.1 ∈ I.1 :=
  colSymm_mem_class_of_mem ⟨π.1⁻¹, (colSymmGroup M).inv_mem π.2⟩ I j

/-- The column-symmetry subgroup `colSymmGroup M` is isomorphic to the direct product
`∏ k, Equiv.Perm I_k` over the nontrivial equal-column index classes `I_1, ..., I_m`. -/
noncomputable def colSymmGroupEquivPi {n : ℕ} (M : Matrix (Fin n) (Fin n) (Fin 2)) :
    colSymmGroup M ≃* ((I : ↥(nontrivialColEquivClasses M)) → Equiv.Perm ↥I.1) := by
  classical
  let cls (j : Fin n) : Finset (Fin n) := Finset.univ.filter fun c ↦ colVec M c = colVec M j
  have hmem_cls : ∀ j c, c ∈ cls j ↔ colVec M c = colVec M j := fun j c ↦ by simp [cls]
  have hcls_mem : ∀ j, 1 < (cls j).card → cls j ∈ nontrivialColEquivClasses M := fun j h ↦ by
    rw [nontrivialColEquivClasses_def, Finset.mem_filter]
    exact ⟨Finset.mem_image.mpr ⟨colVec M j, Finset.mem_univ _, rfl⟩, h⟩
  have hcongr : ∀ {I₁ I₂ : ↥(nontrivialColEquivClasses M)}
      (g : (I : ↥(nontrivialColEquivClasses M)) → Equiv.Perm ↥I.1)
      (hI : I₁.1 = I₂.1) (x₁ : ↥I₁.1) (x₂ : ↥I₂.1) (hx : x₁.1 = x₂.1),
      (g I₁ x₁).1 = (g I₂ x₂).1 := by
    intro I₁ I₂ g hI x₁ x₂ hx
    have hIe : I₁ = I₂ := Subtype.ext hI
    subst hIe; rw [Subtype.ext hx]
  let fwd (g : (I : ↥(nontrivialColEquivClasses M)) → Equiv.Perm ↥I.1) (j : Fin n) : Fin n :=
    if h : 1 < (cls j).card then
      (g ⟨cls j, hcls_mem j h⟩ ⟨j, (hmem_cls j j).mpr rfl⟩).1
    else j
  let bwd (g : (I : ↥(nontrivialColEquivClasses M)) → Equiv.Perm ↥I.1) (j : Fin n) : Fin n :=
    if h : 1 < (cls j).card then
      ((g ⟨cls j, hcls_mem j h⟩).symm ⟨j, (hmem_cls j j).mpr rfl⟩).1
    else j
  have hfwd : ∀ g j (h : 1 < (cls j).card),
      fwd g j = (g ⟨cls j, hcls_mem j h⟩ ⟨j, (hmem_cls j j).mpr rfl⟩).1 := fun g j h ↦ by
    simp [fwd, h]
  have hbwd : ∀ g j (h : 1 < (cls j).card),
      bwd g j = ((g ⟨cls j, hcls_mem j h⟩).symm ⟨j, (hmem_cls j j).mpr rfl⟩).1 := fun g j h ↦ by
    simp [bwd, h]
  have hfwd_of_not : ∀ g j, ¬ 1 < (cls j).card → fwd g j = j := fun g j h ↦ by simp [fwd, h]
  have hbwd_of_not : ∀ g j, ¬ 1 < (cls j).card → bwd g j = j := fun g j h ↦ by simp [bwd, h]
  refine
    { toFun := fun π I ↦
        { toFun := fun j ↦ ⟨π.1 j.1, colSymm_mem_class_of_mem π I j⟩
          invFun := fun j ↦ ⟨π.1⁻¹ j.1, colSymm_inv_mem_class_of_mem π I j⟩
          left_inv := fun j ↦ Subtype.ext (π.1.symm_apply_apply j.1)
          right_inv := fun j ↦ Subtype.ext (π.1.apply_symm_apply j.1) }
      invFun := fun g ↦
        ⟨{ toFun := fwd g
           invFun := bwd g
           left_inv := fun j ↦ by
             by_cases h : 1 < (cls j).card
             · set I : ↥(nontrivialColEquivClasses M) := ⟨cls j, hcls_mem j h⟩
               set y := g I ⟨j, (hmem_cls j j).mpr rfl⟩
               have hy_cls : cls y.1 = cls j := by
                 ext c; simp only [hmem_cls]
                 have hy : y.1 ∈ cls j := y.2
                 rw [hmem_cls] at hy; rw [hy]
               have hy_card : 1 < (cls y.1).card := hy_cls ▸ h
               rw [hfwd g j h, hbwd g y.1 hy_card]
               have hval := hcongr (I₁ := ⟨cls y.1, hcls_mem y.1 hy_card⟩) (I₂ := I)
                 (fun K ↦ (g K).symm) hy_cls ⟨y.1, (hmem_cls y.1 y.1).mpr rfl⟩ y rfl
               exact hval.trans (congrArg Subtype.val ((g I).symm_apply_apply _))
             · rw [hfwd_of_not g j h, hbwd_of_not g j h]
           right_inv := fun j ↦ by
             by_cases h : 1 < (cls j).card
             · set I : ↥(nontrivialColEquivClasses M) := ⟨cls j, hcls_mem j h⟩
               set y := (g I).symm ⟨j, (hmem_cls j j).mpr rfl⟩
               have hy_cls : cls y.1 = cls j := by
                 ext c; simp only [hmem_cls]
                 have hy : y.1 ∈ cls j := y.2
                 rw [hmem_cls] at hy; rw [hy]
               have hy_card : 1 < (cls y.1).card := hy_cls ▸ h
               rw [hbwd g j h, hfwd g y.1 hy_card]
               have hval := hcongr (I₁ := ⟨cls y.1, hcls_mem y.1 hy_card⟩) (I₂ := I)
                 g hy_cls ⟨y.1, (hmem_cls y.1 y.1).mpr rfl⟩ y rfl
               exact hval.trans (congrArg Subtype.val ((g I).apply_symm_apply _))
             · rw [hbwd_of_not g j h, hfwd_of_not g j h] },
         fun j ↦ by
           by_cases h : 1 < (cls j).card
           · rw [Equiv.coe_fn_mk, hfwd g j h]
             exact (hmem_cls j _).mp (g ⟨cls j, hcls_mem j h⟩ ⟨j, (hmem_cls j j).mpr rfl⟩).2
           · rw [Equiv.coe_fn_mk, hfwd_of_not g j h] ⟩
      left_inv := fun π ↦ Subtype.ext <| Equiv.Perm.ext fun j ↦ by
        by_cases h : 1 < (cls j).card
        · dsimp only [MulEquiv.coe_mk, Equiv.coe_fn_mk, Subgroup.coe_mk]
          simp only [fwd, h, ↓reduceDIte]; rfl
        · dsimp only [MulEquiv.coe_mk, Equiv.coe_fn_mk, Subgroup.coe_mk]
          simp only [fwd, h, ↓reduceDIte]
          have hmem : π.1 j ∈ cls j :=
            (hmem_cls j (π.1 j)).mpr ((mem_colSymmGroup_iff M π.1).mp π.2 j)
          have hcard1 : (cls j).card = 1 :=
            Nat.le_antisymm (Nat.le_of_not_lt h)
              (Finset.card_pos.mpr ⟨j, (hmem_cls j j).mpr rfl⟩)
          rcases Finset.card_eq_one.mp hcard1 with ⟨a, ha⟩
          have hmem_a : π.1 j = a := Finset.mem_singleton.mp (ha ▸ hmem)
          have hj_a : j = a := Finset.mem_singleton.mp (ha ▸ ((hmem_cls j j).mpr rfl))
          exact hj_a.trans hmem_a.symm
      right_inv := fun g ↦ funext fun I ↦ Equiv.Perm.ext fun ⟨j, hj⟩ ↦ Subtype.ext <| by
        have hI : I.1 ∈ Finset.univ.image
            (fun v : Fin n → Fin 2 ↦ Finset.univ.filter fun c ↦ colVec M c = v) ∧
            1 < I.1.card := by
          simpa only [nontrivialColEquivClasses_def, Finset.mem_filter] using I.2
        rcases Finset.mem_image.mp hI.1 with ⟨v, _, hv⟩
        have hcls : cls j = I.1 := by
          ext c
          have hjI : j ∈ Finset.univ.filter fun c ↦ colVec M c = v := hv.symm ▸ hj
          have hjv : colVec M j = v := (Finset.mem_filter.mp hjI).2
          rw [hmem_cls, hjv, ← hv, Finset.mem_filter]
          exact ⟨fun h ↦ ⟨Finset.mem_univ _, h⟩, fun h ↦ h.2⟩
        have hcard : 1 < (cls j).card := hcls ▸ hI.2
        dsimp only [MulEquiv.coe_mk, Equiv.coe_fn_mk, Subgroup.coe_mk]
        rw [hfwd g j hcard]
        exact hcongr g hcls ⟨j, (hmem_cls j j).mpr rfl⟩ ⟨j, hj⟩ rfl
      map_mul' := fun π₁ π₂ ↦ funext fun I ↦ Equiv.Perm.ext fun j ↦ Subtype.ext rfl }

/-- A step-two output triple `(σ, τ, classes)` representing the family
`{ (σ, τ * π) | π ∈ S_{I₁} × ... × S_{I_m} }`. -/
structure StepTwoTriple (n : ℕ) where
  /-- A signature-compatible row permutation placing `ρ (σ i)` in row `i`. -/
  rowPerm : Equiv.Perm (Fin n)
  /-- A representative column permutation matching `γ (τ j)` to column `j` of
  `reconstructedMatrix ρ σ`. -/
  colPerm : Equiv.Perm (Fin n)
  /-- The nontrivial equivalence classes `I_1, ..., I_m` of identical column positions in
  `reconstructedMatrix ρ σ`. -/
  colClasses : Finset (Finset (Fin n))
  deriving DecidableEq

private noncomputable def stepTwoEntry {n : ℕ} (ρ γ : Fin n → Fin n → Fin 2)
    (σ : Equiv.Perm (Fin n)) : Option (StepTwoTriple n) :=
  let taus := Finset.univ.filter fun τ ↦ IsValidReconstruction ρ γ σ τ
  if h : taus.Nonempty then
    some ⟨σ, h.choose, nontrivialColEquivClasses (reconstructedMatrix ρ σ)⟩
  else none

/-- Part two of the reconstruction algorithm: enumerate all signature-compatible row permutations
`σ ∈ signatureCompatiblePerms n p ρ γ` that admit at least one matching column permutation `τ`,
paired with the nontrivial identical-column classes
`nontrivialColEquivClasses (reconstructedMatrix ρ σ)`. -/
noncomputable def partTwoTriples (n : ℕ) (p : ℝ) (ρ γ : Fin n → Fin n → Fin 2) :
    Finset (StepTwoTriple n) :=
  (signatureCompatiblePerms n p ρ γ).attach.filterMap (fun ⟨σ, _⟩ ↦ stepTwoEntry ρ γ σ)
    (fun ⟨σ₁, _⟩ ⟨σ₂, _⟩ tr h1 h2 ↦ by
      dsimp only [stepTwoEntry] at h1 h2
      split_ifs at h1 with hne1
      · split_ifs at h2 with hne2
        · rw [Option.mem_def] at h1 h2
          have h1' := Option.some.inj h1
          have h2' := Option.some.inj h2
          have heq : σ₁ = σ₂ := (congrArg StepTwoTriple.rowPerm h1').trans
            (congrArg StepTwoTriple.rowPerm h2').symm
          subst heq; rfl
        · simp at h2
      · simp at h1)

/-- Expand each triple `(σ, τ₀, I_1, ..., I_m)` in `partTwoTriples` by acting on the right with
every `π ∈ colSymmGroup (reconstructedMatrix ρ σ)` to enumerate all valid reconstruction pairs
`(σ, τ)`. -/
noncomputable def partTwoReconstruct (n : ℕ) (p : ℝ) (ρ γ : Fin n → Fin n → Fin 2) :
    Finset (Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :=
  (partTwoTriples n p ρ γ).biUnion fun tr ↦
    (colSymmFinset (reconstructedMatrix ρ tr.rowPerm)).image fun π ↦
      (tr.rowPerm, tr.colPerm * π)

/-- `partTwoReconstruct n p ρ γ` generates precisely the set of all valid reconstruction pairs
`(σ, τ)` of `(ρ, γ)`. -/
theorem partTwoReconstruct_iff_isValidReconstruction {n : ℕ} (p : ℝ)
    (ρ γ : Fin n → Fin n → Fin 2) (σ τ : Equiv.Perm (Fin n)) :
    (σ, τ) ∈ partTwoReconstruct n p ρ γ ↔ IsValidReconstruction ρ γ σ τ := by
  constructor
  · intro h
    rw [partTwoReconstruct, Finset.mem_biUnion] at h
    rcases h with ⟨tr, htr, hmem⟩
    rw [partTwoTriples, Finset.mem_filterMap] at htr
    rcases htr with ⟨⟨σ', hσ'⟩, _, hsome⟩
    dsimp only [stepTwoEntry] at hsome
    split_ifs at hsome with hne
    have htr_eq : (⟨σ', hne.choose, nontrivialColEquivClasses (reconstructedMatrix ρ σ')⟩ :
        StepTwoTriple n) = tr := Option.some.inj hsome
    rw [← htr_eq] at hmem
    simp only [Finset.mem_image, mem_colSymmFinset_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨π, hπ, rfl, rfl⟩
    have hτ₀ : IsValidReconstruction ρ γ σ' hne.choose :=
      (Finset.mem_filter.mp hne.choose_spec).2
    rw [isValidReconstruction_iff] at hτ₀ ⊢
    intro i j
    have hcol : colVec (reconstructedMatrix ρ σ') (π j) =
        colVec (reconstructedMatrix ρ σ') j := (mem_colSymmGroup_iff _ π).mp hπ j
    have hM := congrFun hcol i
    simp only [colVec_apply, reconstructedMatrix_apply] at hM
    rw [Equiv.Perm.mul_apply, ← hτ₀ i (π j), hM]
  · intro hvalid
    have hσmem := mem_signatureCompatiblePerms_of_isValidReconstruction p hvalid
    have hne : (Finset.univ.filter fun τ' ↦ IsValidReconstruction ρ γ σ τ').Nonempty :=
      ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvalid⟩⟩
    let tr : StepTwoTriple n :=
      ⟨σ, hne.choose, nontrivialColEquivClasses (reconstructedMatrix ρ σ)⟩
    have htr : tr ∈ partTwoTriples n p ρ γ := by
      rw [partTwoTriples, Finset.mem_filterMap]
      refine ⟨⟨σ, hσmem⟩, Finset.mem_attach _ _, ?_⟩
      dsimp only [stepTwoEntry]
      rw [dite_eq_left_of_eq_true (eq_true hne)]
    have hτ₀ : IsValidReconstruction ρ γ σ hne.choose := (Finset.mem_filter.mp hne.choose_spec).2
    let π : Equiv.Perm (Fin n) := hne.choose⁻¹ * τ
    have hπ : π ∈ colSymmGroup (reconstructedMatrix ρ σ) := by
      rw [mem_colSymmGroup_iff]; intro j; funext i
      simp only [colVec_apply, reconstructedMatrix_apply, π, Equiv.Perm.mul_apply]
      rw [isValidReconstruction_iff] at hτ₀ hvalid
      have h1 : ρ (σ i) (hne.choose⁻¹ (τ j)) = γ (hne.choose (hne.choose⁻¹ (τ j))) i :=
        hτ₀ i (hne.choose⁻¹ (τ j))
      rw [show hne.choose (hne.choose⁻¹ (τ j)) = τ j by simp] at h1
      exact h1.trans (hvalid i j).symm
    rw [partTwoReconstruct, Finset.mem_biUnion]
    refine ⟨tr, htr, Finset.mem_image.mpr
      ⟨π, (mem_colSymmFinset_iff _ π).mpr hπ, ?_⟩⟩
    simp [tr, π]

/-- The combined two-step reconstruction algorithm: runs `partOneReconstruct` and, if it returns
`some (σ, τ)`, outputs `{(σ, τ)}`; otherwise falls back to `partTwoReconstruct`. -/
noncomputable def reconstructAll (n : ℕ) (p : ℝ) (ρ γ : Fin n → Fin n → Fin 2) :
    Finset (Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :=
  match partOneReconstruct n p ρ γ with
  | some p₀ => {p₀}
  | none => partTwoReconstruct n p ρ γ

/-- On any shredding `(ρ, γ)` of `M`, the combined two-step algorithm `reconstructAll` outputs
every valid reconstruction pair `(σ, τ)` and nothing else. -/
theorem reconstructAll_iff_isValidReconstruction {n : ℕ} (p : ℝ)
    {M : Matrix (Fin n) (Fin n) (Fin 2)} {ρ γ : Fin n → Fin n → Fin 2}
    (hshred : IsShreddingOf M ρ γ) (σ τ : Equiv.Perm (Fin n)) :
    (σ, τ) ∈ reconstructAll n p ρ γ ↔ IsValidReconstruction ρ γ σ τ := by
  rw [reconstructAll]
  cases h : partOneReconstruct n p ρ γ with
  | none => exact partTwoReconstruct_iff_isValidReconstruction p ρ γ σ τ
  | some p₀ =>
    rcases p₀ with ⟨σ₀, τ₀⟩
    have hsome := (partOneReconstruct_eq_some_iff p hshred σ₀ τ₀).mp h
    have hrecon := isUniquelyReconstructible_of_terminatesAtStepOne hsome.1
    simp only [Finset.mem_singleton, Prod.mk.injEq]
    refine ⟨fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ hsome.2, fun hv ↦ ?_⟩
    have hpair : (σ, τ) = (σ₀, τ₀) :=
      ((isUniquelyReconstructible_iff M).mp hrecon ρ γ hshred).unique hv hsome.2
    exact ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩

end Papers.arxiv_2310_16715
