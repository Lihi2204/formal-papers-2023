module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna A. Taranenko, "Products of
   multidimensional matrices, stochastic matrices, and permanents", arXiv:2303.17278,
   https://arxiv.org/abs/2303.17278. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_17278.Operations
public import Papers.arxiv_2303_17278.Designs

/-!
# Auxiliary Combinatorial Lemmas for Outer and Kronecker Product Permanents

Helper lemmas on diagonals of outer products, exact `(0, 1)`-permanent counting in dimension `3`,
and inclusion-exclusion over Kronecker-product diagonals supporting
`Papers.arxiv_2303_17278.PermanentProducts`.
-/

@[expose] public section

namespace Papers.arxiv_2303_17278

open Hypermatrix

/-! ### General permanent helpers -/

theorem permanent_finCongr {d₁ d₂ n : ℕ} {R : Type*} [CommSemiring R]
    (h : d₁ = d₂) (A : Hypermatrix d₁ (Fin n) R) :
    permanent (fun α : Fin d₂ → Fin n ↦ A (α ∘ finCongr h)) = A.permanent := by
  subst h
  rfl

theorem permanent_allOnesTensor_succ (r n : ℕ) (R : Type*) [CommSemiring R] :
    (allOnesTensor (r + 1) (Fin n) : Hypermatrix (r + 1) (Fin n) R).permanent =
      (n.factorial : R) ^ r := by
  rw [permanent_succ_eq_sum_perm]
  simp [allOnesTensor_apply, Fintype.card_perm]

theorem permanent_cast_nat_real {d n : ℕ} (A : Hypermatrix d (Fin n) ℕ) :
    ((A.permanent : ℕ) : ℝ) = permanent (fun α ↦ (A α : ℝ)) := by
  rw [permanent_def, permanent_def, Nat.cast_sum]
  exact Finset.sum_congr rfl fun D _ ↦ Nat.cast_prod _ _

theorem permanent_zero_of_pos {d n : ℕ} {R : Type*} [CommSemiring R] (hn : 1 ≤ n) :
    (0 : Hypermatrix d (Fin n) R).permanent = 0 := by
  rw [permanent_def]
  refine Finset.sum_eq_zero fun D hD ↦ ?_
  have hcard : D.card = n := ((isDiagonal_iff D).mp (mem_diagonals_iff.mp hD)).1
  obtain ⟨α, hα⟩ := Finset.card_pos.mp (hcard ▸ hn)
  exact Finset.prod_eq_zero hα rfl

lemma IsZeroOne.kroneckerProd {d n₁ n₂ : ℕ} {R : Type*} [MulZeroOneClass R]
    {A : Hypermatrix d (Fin n₁) R} {B : Hypermatrix d (Fin n₂) R}
    (hA : IsZeroOne A) (hB : IsZeroOne B) : IsZeroOne (kroneckerProd A B) := by
  intro α
  rcases hA (fun k ↦ (α k).divNat) with h1 | h1 <;>
    rcases hB (fun k ↦ (α k).modNat) with h2 | h2 <;>
    simp [kroneckerProd_apply, h1, h2]

/-! ### Outer product diagonal helpers -/

/-- Combine a diagonal `D₁` of order `n` and a diagonal `D₂` of order `n` along a permutation
`σ : Equiv.Perm (Fin n)` into a diagonal of `Fin (d₁ + d₂) → Fin n`. -/
noncomputable def combineOuterDiag {d₁ d₂ n : ℕ}
    (D₁ : Finset (Fin d₁ → Fin n)) (h₁ : IsDiagonal D₁)
    (D₂ : Finset (Fin d₂ → Fin n)) (h₂ : IsDiagonal D₂)
    (σ : Equiv.Perm (Fin n)) : Finset (Fin (d₁ + d₂) → Fin n) :=
  let e₁ : Fin n ≃ D₁ := (D₁.equivFinOfCardEq ((isDiagonal_iff D₁).mp h₁).1).symm
  let e₂ : Fin n ≃ D₂ := (D₂.equivFinOfCardEq ((isDiagonal_iff D₂).mp h₂).1).symm
  Finset.univ.image fun i : Fin n ↦ concatIdx (e₁ i).1 (e₂ (σ i)).1

lemma combineOuterDiag_inj {d₁ d₂ n : ℕ}
    (D₁ : Finset (Fin d₁ → Fin n)) (h₁ : IsDiagonal D₁)
    (D₂ : Finset (Fin d₂ → Fin n)) (h₂ : IsDiagonal D₂)
    (σ : Equiv.Perm (Fin n)) :
    Function.Injective (fun i : Fin n ↦
      let e₁ : Fin n ≃ D₁ := (D₁.equivFinOfCardEq ((isDiagonal_iff D₁).mp h₁).1).symm
      let e₂ : Fin n ≃ D₂ := (D₂.equivFinOfCardEq ((isDiagonal_iff D₂).mp h₂).1).symm
      concatIdx (e₁ i).1 (e₂ (σ i)).1) := by
  intro i j hij
  let e₁ : Fin n ≃ D₁ := (D₁.equivFinOfCardEq ((isDiagonal_iff D₁).mp h₁).1).symm
  have h1 : (e₁ i).1 = (e₁ j).1 := funext fun a ↦ by
    simpa [concatIdx_apply_castAdd] using congrFun hij (Fin.castAdd d₂ a)
  exact e₁.injective (Subtype.ext h1)

lemma combineOuterDiag_isDiagonal {d₁ d₂ n : ℕ}
    (D₁ : Finset (Fin d₁ → Fin n)) (h₁ : IsDiagonal D₁)
    (D₂ : Finset (Fin d₂ → Fin n)) (h₂ : IsDiagonal D₂)
    (σ : Equiv.Perm (Fin n)) :
    IsDiagonal (combineOuterDiag D₁ h₁ D₂ h₂ σ) := by
  let e₁ : Fin n ≃ D₁ := (D₁.equivFinOfCardEq ((isDiagonal_iff D₁).mp h₁).1).symm
  let e₂ : Fin n ≃ D₂ := (D₂.equivFinOfCardEq ((isDiagonal_iff D₂).mp h₂).1).symm
  refine (isDiagonal_iff _).mpr ⟨?_, ?_⟩
  · rw [combineOuterDiag, Finset.card_image_of_injective _ (combineOuterDiag_inj D₁ h₁ D₂ h₂ σ),
      Finset.card_univ, Fintype.card_fin]
  · intro γ₁ hγ₁ γ₂ hγ₂ hne k
    rcases Finset.mem_image.mp hγ₁ with ⟨i, -, rfl⟩
    rcases Finset.mem_image.mp hγ₂ with ⟨j, -, rfl⟩
    have hij : i ≠ j := fun h ↦ hne (by subst h; rfl)
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) k
    · simp only [concatIdx_apply_castAdd]
      exact ((isDiagonal_iff D₁).mp h₁).2 (e₁ i).1 (e₁ i).2 (e₁ j).1 (e₁ j).2
        (fun h ↦ hij (e₁.injective (Subtype.ext h))) a
    · simp only [concatIdx_apply_natAdd]
      exact ((isDiagonal_iff D₂).mp h₂).2 (e₂ (σ i)).1 (e₂ (σ i)).2 (e₂ (σ j)).1 (e₂ (σ j)).2
        (fun h ↦ hij (σ.injective (e₂.injective (Subtype.ext h)))) b

lemma prod_combineOuterDiag {d₁ d₂ n : ℕ} {R : Type*} [CommSemiring R]
    (A : Hypermatrix d₁ (Fin n) R) (B : Hypermatrix d₂ (Fin n) R)
    (D₁ : Finset (Fin d₁ → Fin n)) (h₁ : IsDiagonal D₁)
    (D₂ : Finset (Fin d₂ → Fin n)) (h₂ : IsDiagonal D₂)
    (σ : Equiv.Perm (Fin n)) :
    ∏ γ ∈ combineOuterDiag D₁ h₁ D₂ h₂ σ, outerProd A B γ =
      (∏ α ∈ D₁, A α) * (∏ β ∈ D₂, B β) := by
  let e₁ : Fin n ≃ D₁ := (D₁.equivFinOfCardEq ((isDiagonal_iff D₁).mp h₁).1).symm
  let e₂ : Fin n ≃ D₂ := (D₂.equivFinOfCardEq ((isDiagonal_iff D₂).mp h₂).1).symm
  rw [combineOuterDiag, Finset.prod_image (fun _ _ _ _ h ↦ combineOuterDiag_inj D₁ h₁ D₂ h₂ σ h)]
  simp_rw [outerProd_apply_concatIdx]
  rw [Finset.prod_mul_distrib]
  congr 1
  · exact (Fintype.prod_equiv e₁ (fun i ↦ A (e₁ i).1) (fun x : D₁ ↦ A x.1) (fun _ ↦ rfl)).trans
      (Finset.prod_coe_sort D₁ A)
  · exact (Fintype.prod_equiv (σ.trans e₂) (fun i ↦ B (e₂ (σ i)).1) (fun x : D₂ ↦ B x.1)
      (fun _ ↦ rfl)).trans (Finset.prod_coe_sort D₂ B)

lemma image_projLeft_combineOuterDiag {d₁ d₂ n : ℕ}
    (D₁ : Finset (Fin d₁ → Fin n)) (h₁ : IsDiagonal D₁)
    (D₂ : Finset (Fin d₂ → Fin n)) (h₂ : IsDiagonal D₂)
    (σ : Equiv.Perm (Fin n)) :
    (combineOuterDiag D₁ h₁ D₂ h₂ σ).image (fun γ i ↦ γ (Fin.castAdd d₂ i)) = D₁ := by
  ext α
  simp only [combineOuterDiag, Finset.mem_image, Finset.mem_univ, true_and]
  let e₁ : Fin n ≃ D₁ := (D₁.equivFinOfCardEq ((isDiagonal_iff D₁).mp h₁).1).symm
  let e₂ : Fin n ≃ D₂ := (D₂.equivFinOfCardEq ((isDiagonal_iff D₂).mp h₂).1).symm
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    convert (e₁ i).2
    dsimp [e₁]; exact concatIdx_apply_castAdd _ _ _
  · intro hα
    refine ⟨concatIdx α (e₂ (σ (e₁.symm ⟨α, hα⟩))).1, ⟨e₁.symm ⟨α, hα⟩, ?_⟩,
      funext fun a ↦ by simp⟩
    congr 1
    exact congrArg Subtype.val (e₁.apply_symm_apply ⟨α, hα⟩)

lemma image_projRight_combineOuterDiag {d₁ d₂ n : ℕ}
    (D₁ : Finset (Fin d₁ → Fin n)) (h₁ : IsDiagonal D₁)
    (D₂ : Finset (Fin d₂ → Fin n)) (h₂ : IsDiagonal D₂)
    (σ : Equiv.Perm (Fin n)) :
    (combineOuterDiag D₁ h₁ D₂ h₂ σ).image (fun γ j ↦ γ (Fin.natAdd d₁ j)) = D₂ := by
  ext β
  simp only [combineOuterDiag, Finset.mem_image, Finset.mem_univ, true_and]
  let e₁ : Fin n ≃ D₁ := (D₁.equivFinOfCardEq ((isDiagonal_iff D₁).mp h₁).1).symm
  let e₂ : Fin n ≃ D₂ := (D₂.equivFinOfCardEq ((isDiagonal_iff D₂).mp h₂).1).symm
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    convert (e₂ (σ i)).2
    dsimp [e₂]; exact concatIdx_apply_natAdd _ _ _
  · intro hβ
    let i := σ.symm (e₂.symm ⟨β, hβ⟩)
    refine ⟨concatIdx (e₁ i).1 β, ⟨i, ?_⟩, funext fun b ↦ by simp⟩
    congr 1
    have h1 : σ i = e₂.symm ⟨β, hβ⟩ := σ.apply_symm_apply _
    rw [h1]
    exact congrArg Subtype.val (e₂.apply_symm_apply ⟨β, hβ⟩)

/-! ### Exact 3D `(0, 1)`-permanent counter helpers for Remarks 1 and 2 -/

/-- Entry predicate for the `3 × 3 × 3` counterexample matrix in Remark 1. -/
def remark1Slice (b r c : Fin 3) : ℕ :=
  if (b = 0 ∧ (r = 0 ∧ c = 0 ∨ r = 1 ∧ c = 2)) ∨
     (b = 1 ∧ (r = 1 ∧ c = 1 ∨ r = 2 ∧ c = 0)) ∨
     (b = 2 ∧ (r = 0 ∧ c = 1 ∨ r = 2 ∧ c = 2)) then 1 else 0

/-- The `3`-dimensional `(0, 1)`-hypermatrix of order `3` over `ℕ` from Remark 1. -/
def remark1MatNat : Hypermatrix 3 (Fin 3) ℕ :=
  fun α ↦ remark1Slice (α 0) (α 1) (α 2)

@[simp] lemma remark1MatNat_apply (α : Fin 3 → Fin 3) :
    remark1MatNat α = remark1Slice (α 0) (α 1) (α 2) := rfl

lemma isZeroOne_remark1MatNat : IsZeroOne remark1MatNat := fun α ↦ by
  dsimp [remark1MatNat, remark1Slice]; split_ifs <;> simp

/-- Boolean entry indicator for `kroneckerProd remark1MatNat remark1MatNat`. -/
def remark1Step (b : Fin 9) (r c : Fin 9) : Bool :=
  let b1 : Fin 3 := ⟨b.1 / 3, Nat.div_lt_of_lt_mul (show b.1 < 3 * 3 by omega)⟩
  let b2 : Fin 3 := ⟨b.1 % 3, Nat.mod_lt b.1 (by decide)⟩
  let r1 : Fin 3 := ⟨r.1 / 3, Nat.div_lt_of_lt_mul (show r.1 < 3 * 3 by omega)⟩
  let r2 : Fin 3 := ⟨r.1 % 3, Nat.mod_lt r.1 (by decide)⟩
  let c1 : Fin 3 := ⟨c.1 / 3, Nat.div_lt_of_lt_mul (show c.1 < 3 * 3 by omega)⟩
  let c2 : Fin 3 := ⟨c.1 % 3, Nat.mod_lt c.1 (by decide)⟩
  remark1Slice b1 r1 c1 == 1 && remark1Slice b2 r2 c2 == 1

lemma remark1Step_iff (b r c : Fin 9) :
    remark1Step b r c = true ↔
      (kroneckerProd remark1MatNat remark1MatNat) ![b, r, c] = 1 := by
  have hdiv : ∀ x : Fin 9, finProdFinEquiv.symm x =
      (⟨x.1 / 3, Nat.div_lt_of_lt_mul (show x.1 < 3 * 3 by omega)⟩,
       ⟨x.1 % 3, Nat.mod_lt x.1 (by decide)⟩) := by
    intro x; apply finProdFinEquiv.injective; ext; simp [finProdFinEquiv]
  have hc2 : (![b, r, c] : Fin 3 → Fin 9) 2 = c := rfl
  simp only [remark1Step, kroneckerProd_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hc2,
    hdiv, remark1MatNat, Bool.and_eq_true, beq_iff_eq]
  change remark1Slice _ _ _ = 1 ∧ remark1Slice _ _ _ = 1 ↔
    remark1Slice _ _ _ * remark1Slice _ _ _ = 1
  exact ⟨fun ⟨h1, h2⟩ ↦ by rw [h1, h2],
    fun h ↦ ⟨Nat.eq_one_of_mul_eq_one_right h, Nat.eq_one_of_mul_eq_one_left h⟩⟩

/-- List of valid `(r, c)` pairs in slice `b` for a Boolean `3`-dimensional `(0, 1)`-table. -/
def candidates01 (n : ℕ) (step : Fin n → Fin n → Fin n → Bool) (b : Fin n) :
    List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun r ↦
    ((List.finRange n).filter fun c ↦ step b r c).map fun c ↦ (r, c)

lemma mem_candidates01_iff {n : ℕ} (step : Fin n → Fin n → Fin n → Bool) (b r c : Fin n) :
    (r, c) ∈ candidates01 n step b ↔ step b r c = true := by
  simp [candidates01]

lemma nodup_candidates01 {n : ℕ} (step : Fin n → Fin n → Fin n → Bool) (b : Fin n) :
    (candidates01 n step b).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun r _ ↦ ((List.nodup_finRange n).filter _).map
      (fun _ _ h ↦ (Prod.mk.inj h).2), (List.nodup_finRange n).imp fun hne p hp₁ hp₂ ↦ ?_⟩
  rcases List.mem_map.mp hp₁ with ⟨c₁, _, rfl⟩
  rcases List.mem_map.mp hp₂ with ⟨c₂, _, hEq⟩
  exact hne (Prod.mk.inj hEq).1.symm

/-- Backtracking counter for valid `(0, 1)`-diagonals extending `usedR` and `usedC`. -/
def count01Ext (n : ℕ) (step : Fin n → Fin n → Fin n → Bool) :
    ℕ → List (Fin n) → List (Fin n) → ℕ
  | 0, _, _ => 1
  | m + 1, usedR, usedC =>
      if h : m + 1 ≤ n then
        let b : Fin n := ⟨n - 1 - m, by omega⟩
        ((candidates01 n step b).filter fun p ↦
          decide (p.1 ∉ usedR ∧ p.2 ∉ usedC)).foldl
          (fun acc p ↦ acc + count01Ext n step m (p.1 :: usedR) (p.2 :: usedC))
          0
      else 0

lemma foldl_add_eq_sum {α : Type*} (l : List α) (f : α → ℕ) (init : ℕ) :
    l.foldl (fun acc x ↦ acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    omega

lemma count01Ext_eq_card (n : ℕ) (step : Fin n → Fin n → Fin n → Bool)
    (m : ℕ) (hm : m ≤ n) (usedR usedC : List (Fin n)) :
    count01Ext n step m usedR usedC =
      (Finset.univ.filter fun q : (Fin m → Fin n) × (Fin m → Fin n) ↦
        (∀ i : Fin m, step ⟨n - 1 - (m - 1 - i.1), by omega⟩ (q.1 i) (q.2 i) = true) ∧
        (∀ i : Fin m, q.1 i ∉ usedR ∧ q.2 i ∉ usedC) ∧
        Function.Injective q.1 ∧ Function.Injective q.2).card := by
  induction m generalizing usedR usedC with
  | zero =>
    simp only [count01Ext]
    have huniv : (Finset.univ.filter fun q : (Fin 0 → Fin n) × (Fin 0 → Fin n) ↦
        (∀ i : Fin 0, step ⟨n - 1 - (0 - 1 - i.1), by omega⟩ (q.1 i) (q.2 i) = true) ∧
        (∀ i : Fin 0, q.1 i ∉ usedR ∧ q.2 i ∉ usedC) ∧
        Function.Injective q.1 ∧ Function.Injective q.2) = Finset.univ := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, IsEmpty.forall_iff]
      exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩⟩
    rw [huniv, Finset.card_univ]
    simp
  | succ m ih =>
    let b : Fin n := ⟨n - 1 - m, by omega⟩
    let cand : List (Fin n × Fin n) :=
      (candidates01 n step b).filter fun p ↦ decide (p.1 ∉ usedR ∧ p.2 ∉ usedC)
    have hcand_nodup : cand.Nodup := List.Nodup.filter _ (nodup_candidates01 step b)
    have hmem_cand : ∀ p : Fin n × Fin n, p ∈ cand ↔
        step b p.1 p.2 = true ∧ p.1 ∉ usedR ∧ p.2 ∉ usedC := by
      intro p
      dsimp [cand]
      rw [List.mem_filter, mem_candidates01_iff, decide_eq_true_eq]
    let valid (uR uC : List (Fin n)) (k : ℕ) :=
      Finset.univ.filter fun q : (Fin k → Fin n) × (Fin k → Fin n) ↦
        (∀ i : Fin k, step ⟨n - 1 - (k - 1 - i.1), by omega⟩ (q.1 i) (q.2 i) = true) ∧
        (∀ i : Fin k, q.1 i ∉ uR ∧ q.2 i ∉ uC) ∧
        Function.Injective q.1 ∧ Function.Injective q.2
    have hpart : valid usedR usedC (m + 1) =
        cand.toFinset.biUnion fun p ↦
          (valid (p.1 :: usedR) (p.2 :: usedC) m).image fun q ↦
            (Fin.cons (α := fun _ ↦ Fin n) p.1 q.1, Fin.cons (α := fun _ ↦ Fin n) p.2 q.2) := by
      ext ⟨f, g⟩
      simp only [valid, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        List.mem_toFinset, hmem_cand, Finset.mem_image, Prod.mk.injEq, List.mem_cons, not_or]
      constructor
      · rintro ⟨hstep, hused, hfinj, hginj⟩
        refine ⟨(f 0, g 0), ⟨by simpa [b] using hstep 0, hused 0⟩,
          ⟨(Fin.tail f, Fin.tail g), ⟨?_, ?_, ?_, ?_⟩,
            Fin.cons_self_tail f, Fin.cons_self_tail g⟩⟩
        · intro i
          have hs := hstep i.succ
          have hidx : (⟨n - 1 - (m + 1 - 1 - i.succ.1), by omega⟩ : Fin n) =
              ⟨n - 1 - (m - 1 - i.1), by omega⟩ := Fin.ext (by simp; omega)
          rwa [hidx] at hs
        · intro i
          rcases hused i.succ with ⟨hr, hc⟩
          have hne1 : f i.succ ≠ f 0 := fun h ↦ Fin.succ_ne_zero i (hfinj h)
          have hne2 : g i.succ ≠ g 0 := fun h ↦ Fin.succ_ne_zero i (hginj h)
          exact ⟨⟨hne1, hr⟩, ⟨hne2, hc⟩⟩
        · intro i j h; exact Fin.succ_inj.mp (hfinj h)
        · intro i j h; exact Fin.succ_inj.mp (hginj h)
      · rintro ⟨p, ⟨hp_step, hp_used⟩, ⟨f', g'⟩, ⟨hstep', hused', hf'inj, hg'inj⟩, rfl, rfl⟩
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro i
          refine Fin.cases ?_ (fun j ↦ ?_) i
          · simpa [b] using hp_step
          · have hs := hstep' j
            have hidx : (⟨n - 1 - (m + 1 - 1 - j.succ.1), by omega⟩ : Fin n) =
                ⟨n - 1 - (m - 1 - j.1), by omega⟩ := Fin.ext (by simp; omega)
            rwa [hidx]
        · intro i
          refine Fin.cases hp_used (fun j ↦ ?_) i
          rcases hused' j with ⟨⟨_, hr⟩, ⟨_, hc⟩⟩
          exact ⟨hr, hc⟩
        · intro i j h
          refine Fin.cases (Fin.cases (fun _ ↦ rfl) (fun j' h ↦ ?_) j)
            (fun i' ↦ Fin.cases (fun h ↦ ?_) (fun j' h ↦ congrArg Fin.succ (hf'inj h)) j) i h
          · exact absurd (by simpa using h.symm) (hused' j').1.1
          · exact absurd (by simpa using h) (hused' i').1.1
        · intro i j h
          refine Fin.cases (Fin.cases (fun _ ↦ rfl) (fun j' h ↦ ?_) j)
            (fun i' ↦ Fin.cases (fun h ↦ ?_) (fun j' h ↦ congrArg Fin.succ (hg'inj h)) j) i h
          · exact absurd (by simpa using h.symm) (hused' j').2.1
          · exact absurd (by simpa using h) (hused' i').2.1
    have hdisj : Set.PairwiseDisjoint (cand.toFinset : Set (Fin n × Fin n)) fun p ↦
        (valid (p.1 :: usedR) (p.2 :: usedC) m).image fun q ↦
          (Fin.cons (α := fun _ ↦ Fin n) p.1 q.1, Fin.cons (α := fun _ ↦ Fin n) p.2 q.2) := by
      intro p₁ _ p₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro fg h1 h2
      rcases Finset.mem_image.mp h1 with ⟨q₁, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨q₂, _, hEq⟩
      apply hne
      exact Prod.ext (congrFun (Prod.mk.inj hEq).1 0).symm
        (congrFun (Prod.mk.inj hEq).2 0).symm
    have hcard_img : ∀ p : Fin n × Fin n,
        ((valid (p.1 :: usedR) (p.2 :: usedC) m).image fun q ↦
          (Fin.cons (α := fun _ ↦ Fin n) p.1 q.1, Fin.cons (α := fun _ ↦ Fin n) p.2 q.2)).card =
        (valid (p.1 :: usedR) (p.2 :: usedC) m).card := by
      intro p
      refine Finset.card_image_of_injective _ fun q₁ q₂ h ↦ Prod.ext ?_ ?_
      · funext j; simpa using congrFun (Prod.mk.inj h).1 j.succ
      · funext j; simpa using congrFun (Prod.mk.inj h).2 j.succ
    have hdef : count01Ext n step (m + 1) usedR usedC =
        cand.foldl (fun acc p ↦
          acc + count01Ext n step m (p.1 :: usedR) (p.2 :: usedC)) 0 := by
      simp [count01Ext, hm, cand, b]
    rw [hdef, foldl_add_eq_sum, zero_add]
    change _ = (valid usedR usedC (m + 1)).card
    rw [hpart, Finset.card_biUnion hdisj]
    simp_rw [hcard_img, ih (Nat.le_of_succ_le hm)]
    rw [← List.sum_toFinset _ hcand_nodup]

lemma permanent_three_eq_count01Ext {n : ℕ} (M : Hypermatrix 3 (Fin n) ℕ)
    (h01 : IsZeroOne M) (step : Fin n → Fin n → Fin n → Bool)
    (hstep : ∀ b r c : Fin n, step b r c = true ↔ M ![b, r, c] = 1) :
    M.permanent = count01Ext n step n [] [] := by
  rw [count01Ext_eq_card n step n le_rfl [] [], permanent_succ_eq_sum_perm, Finset.card_eq_sum_ones]
  let e : (Fin 2 → Equiv.Perm (Fin n)) ≃ Equiv.Perm (Fin n) × Equiv.Perm (Fin n) :=
    { toFun := fun σ ↦ (σ 0, σ 1)
      invFun := fun p k ↦ Fin.cases p.1 (fun _ ↦ p.2) k
      left_inv := fun σ ↦ funext fun k ↦ by fin_cases k <;> rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.sum_equiv e
    (fun σ : Fin 2 → Equiv.Perm (Fin n) ↦ ∏ i : Fin n, M (Fin.cons i (fun k : Fin 2 ↦ σ k i)))
    (fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) ↦ ∏ i : Fin n, M ![i, p.1 i, p.2 i])
    (fun σ ↦ Finset.prod_congr rfl fun i _ ↦
      congrArg M (funext fun l ↦ by fin_cases l <;> rfl))]
  refine Finset.sum_bij_ne_zero (fun p _ _ ↦ (p.1, p.2)) ?_ ?_ ?_ ?_
  · intro p _ hprod
    have hall : ∀ i : Fin n, M ![i, p.1 i, p.2 i] = 1 := fun i ↦
      (h01 _).resolve_left fun h0 ↦ hprod (Finset.prod_eq_zero (Finset.mem_univ i) h0)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨fun i ↦ ?_, fun _ ↦ by simp,
      p.1.injective, p.2.injective⟩⟩
    have hidx : (⟨n - 1 - (n - 1 - i.1), by omega⟩ : Fin n) = i := Fin.ext (by simp; omega)
    rw [hidx, hstep]
    exact hall i
  · intro p₁ _ _ p₂ _ _ h
    exact Prod.ext
      (Equiv.ext fun i ↦ congrFun (Prod.mk.inj h).1 i)
      (Equiv.ext fun i ↦ congrFun (Prod.mk.inj h).2 i)
  · intro q hq _
    rcases (Finset.mem_filter.mp hq).2 with ⟨hs, -, hq1, hq2⟩
    let p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) :=
      (Equiv.ofBijective q.1 ((Finite.injective_iff_bijective).mp hq1),
       Equiv.ofBijective q.2 ((Finite.injective_iff_bijective).mp hq2))
    refine ⟨p, Finset.mem_univ _, ?_, Prod.ext (funext fun _ ↦ rfl) (funext fun _ ↦ rfl)⟩
    have hprod1 : ∏ i : Fin n, M ![i, p.1 i, p.2 i] = 1 := by
      refine Finset.prod_eq_one fun i _ ↦ ?_
      have hidx : (⟨n - 1 - (n - 1 - i.1), by omega⟩ : Fin n) = i := Fin.ext (by simp; omega)
      have hsi := hs i
      rw [hidx, hstep] at hsi
      exact hsi
    simp [hprod1]
  · intro p _ hprod
    refine Finset.prod_eq_one fun i _ ↦
      (h01 _).resolve_left fun h0 ↦ hprod (Finset.prod_eq_zero (Finset.mem_univ i) h0)

/-- The `3`-dimensional `(0, 1)`-hypermatrix `B` of order `2` over `ℕ` from Remark 2. -/
def remark2BMatNat : Hypermatrix 3 (Fin 2) ℕ :=
  fun α ↦ if α 0 + α 1 + α 2 = 1 then 1 else 0

lemma isZeroOne_remark2BMatNat : IsZeroOne remark2BMatNat := fun α ↦ by
  dsimp [remark2BMatNat]; split_ifs <;> simp

/-- Boolean entry indicator for `kroneckerProd (allOnesTensor 3 (Fin 2)) remark2BMatNat`. -/
def remark2Step (b r c : Fin 4) : Bool :=
  (kroneckerProd (allOnesTensor 3 (Fin 2) : Hypermatrix 3 (Fin 2) ℕ)
    remark2BMatNat) ![b, r, c] == 1

/-! ### Kronecker diagonal helpers for Theorem 9 -/

/-- Canonical enumeration `Fin n ≃ D` of an `n`-element diagonal `D`. -/
noncomputable def diagEquiv {d n : ℕ}
    (D : Finset (Fin d → Fin n)) (h : IsDiagonal D) : Fin n ≃ D :=
  (D.equivFinOfCardEq ((isDiagonal_iff D).mp h).1).symm

/-- Lift a diagonal `D_A` of `A` and `n₁` diagonals `f p₁` of `B` to a Kronecker diagonal. -/
noncomputable def kronDiagLeft {d n₁ n₂ : ℕ}
    (D_A : Finset (Fin d → Fin n₁)) (hA : IsDiagonal D_A)
    (f : Fin n₁ → {D_B : Finset (Fin d → Fin n₂) // IsDiagonal D_B}) :
    Finset (Fin d → Fin (n₁ * n₂)) :=
  Finset.univ.image fun p : Fin n₁ × Fin n₂ ↦
    fun k : Fin d ↦ finProdFinEquiv
      ((diagEquiv D_A hA p.1).1 k, (diagEquiv (f p.1).1 (f p.1).2 p.2).1 k)

lemma kronDiagLeft_inj {d n₁ n₂ : ℕ} (hd : 1 ≤ d)
    (D_A : Finset (Fin d → Fin n₁)) (hA : IsDiagonal D_A)
    (f : Fin n₁ → {D_B : Finset (Fin d → Fin n₂) // IsDiagonal D_B}) :
    Function.Injective (fun p : Fin n₁ × Fin n₂ ↦
      fun k : Fin d ↦ finProdFinEquiv
        ((diagEquiv D_A hA p.1).1 k, (diagEquiv (f p.1).1 (f p.1).2 p.2).1 k)) := by
  intro p₁ p₂ h
  let k₀ : Fin d := ⟨0, hd⟩
  have hk₀ := Prod.ext_iff.mp (finProdFinEquiv.injective (congrFun h k₀))
  have hp1 : p₁.1 = p₂.1 := by
    by_contra hne
    exact ((isDiagonal_iff D_A).mp hA).2 (diagEquiv D_A hA p₁.1).1 (diagEquiv D_A hA p₁.1).2
      (diagEquiv D_A hA p₂.1).1 (diagEquiv D_A hA p₂.1).2
      (fun heq ↦ hne ((diagEquiv D_A hA).injective (Subtype.ext heq))) k₀ hk₀.1
  rcases p₁ with ⟨t, r₁⟩; rcases p₂ with ⟨t₂, r₂⟩; dsimp only at hp1; subst hp1
  congr 1
  by_contra hne
  exact ((isDiagonal_iff (f t).1).mp (f t).2).2
    (diagEquiv (f t).1 (f t).2 r₁).1 (diagEquiv (f t).1 (f t).2 r₁).2
    (diagEquiv (f t).1 (f t).2 r₂).1 (diagEquiv (f t).1 (f t).2 r₂).2
    (fun heq ↦ hne ((diagEquiv (f t).1 (f t).2).injective (Subtype.ext heq))) k₀ hk₀.2

lemma kronDiagLeft_isDiagonal {d n₁ n₂ : ℕ} (hd : 1 ≤ d)
    (D_A : Finset (Fin d → Fin n₁)) (hA : IsDiagonal D_A)
    (f : Fin n₁ → {D_B : Finset (Fin d → Fin n₂) // IsDiagonal D_B}) :
    IsDiagonal (kronDiagLeft D_A hA f) := by
  refine (isDiagonal_iff _).mpr ⟨?_, ?_⟩
  · rw [kronDiagLeft, Finset.card_image_of_injective _ (kronDiagLeft_inj hd D_A hA f),
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  · intro γ₁ hγ₁ γ₂ hγ₂ hne k
    rcases Finset.mem_image.mp hγ₁ with ⟨p₁, -, rfl⟩
    rcases Finset.mem_image.mp hγ₂ with ⟨p₂, -, rfl⟩
    have hpne : p₁ ≠ p₂ := fun h ↦ hne (by subst h; rfl)
    intro hk
    have hpair := Prod.ext_iff.mp (finProdFinEquiv.injective hk)
    by_cases ht : p₁.1 = p₂.1
    · rcases p₁ with ⟨t, r₁⟩; rcases p₂ with ⟨t₂, r₂⟩; dsimp only at ht; subst ht
      have hr : r₁ ≠ r₂ := fun h ↦ hpne (by subst h; rfl)
      exact ((isDiagonal_iff (f t).1).mp (f t).2).2
        (diagEquiv (f t).1 (f t).2 r₁).1 (diagEquiv (f t).1 (f t).2 r₁).2
        (diagEquiv (f t).1 (f t).2 r₂).1 (diagEquiv (f t).1 (f t).2 r₂).2
        (fun heq ↦ hr ((diagEquiv (f t).1 (f t).2).injective (Subtype.ext heq))) k hpair.2
    · exact ((isDiagonal_iff D_A).mp hA).2
        (diagEquiv D_A hA p₁.1).1 (diagEquiv D_A hA p₁.1).2
        (diagEquiv D_A hA p₂.1).1 (diagEquiv D_A hA p₂.1).2
        (fun heq ↦ ht ((diagEquiv D_A hA).injective (Subtype.ext heq))) k hpair.1

lemma prod_kronDiagLeft {d n₁ n₂ : ℕ} {R : Type*} [CommSemiring R] (hd : 1 ≤ d)
    (A : Hypermatrix d (Fin n₁) R) (B : Hypermatrix d (Fin n₂) R)
    (D_A : Finset (Fin d → Fin n₁)) (hA : IsDiagonal D_A)
    (f : Fin n₁ → {D_B : Finset (Fin d → Fin n₂) // IsDiagonal D_B}) :
    ∏ γ ∈ kronDiagLeft D_A hA f, kroneckerProd A B γ =
      (∏ α ∈ D_A, A α) ^ n₂ * ∏ t : Fin n₁, ∏ β ∈ (f t).1, B β := by
  rw [kronDiagLeft, Finset.prod_image (fun _ _ _ _ h ↦ kronDiagLeft_inj hd D_A hA f h)]
  simp_rw [kroneckerProd_apply_finProdFinEquiv]
  rw [Fintype.prod_prod_type]
  simp_rw [Finset.prod_mul_distrib]
  congr 1
  · simp_rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [Finset.prod_pow]
    exact congrArg (· ^ n₂) ((Fintype.prod_equiv (diagEquiv D_A hA)
      (fun t ↦ A (diagEquiv D_A hA t).1) (fun x : D_A ↦ A x.1) (fun _ ↦ rfl)).trans
      (Finset.prod_coe_sort D_A A))
  · refine Finset.prod_congr rfl fun t _ ↦ ?_
    exact (Fintype.prod_equiv (diagEquiv (f t).1 (f t).2)
      (fun r ↦ B (diagEquiv (f t).1 (f t).2 r).1) (fun x : (f t).1 ↦ B x.1)
      (fun _ ↦ rfl)).trans (Finset.prod_coe_sort (f t).1 B)

lemma kronDiagLeft_injective {d n₁ n₂ : ℕ} (hd : 1 ≤ d) (hn₂ : 1 ≤ n₂)
    {D_A₁ D_A₂ : Finset (Fin d → Fin n₁)} {hA₁ : IsDiagonal D_A₁} {hA₂ : IsDiagonal D_A₂}
    {f₁ f₂ : Fin n₁ → {D_B : Finset (Fin d → Fin n₂) // IsDiagonal D_B}}
    (heq : kronDiagLeft D_A₁ hA₁ f₁ = kronDiagLeft D_A₂ hA₂ f₂) :
    D_A₁ = D_A₂ ∧ ∀ t : Fin n₁, f₁ t = f₂ t := by
  have himgA : ∀ (D_A : Finset (Fin d → Fin n₁)) (hA : IsDiagonal D_A)
      (f : Fin n₁ → {D_B : Finset (Fin d → Fin n₂) // IsDiagonal D_B}),
      (kronDiagLeft D_A hA f).image (fun γ k ↦ (finProdFinEquiv.symm (γ k)).1) = D_A := by
    intro D_A hA f
    ext α; dsimp only [kronDiagLeft]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨p, rfl⟩, rfl⟩; dsimp only; simp only [Equiv.symm_apply_apply]
      exact (diagEquiv D_A hA p.1).2
    · intro hα
      refine ⟨_, ⟨((diagEquiv D_A hA).symm ⟨α, hα⟩, ⟨0, hn₂⟩), rfl⟩, funext fun k ↦ ?_⟩
      simp
  have hD : D_A₁ = D_A₂ := by
    have h := congrArg (Finset.image fun γ k ↦ (finProdFinEquiv.symm (γ k)).1) heq
    rwa [himgA, himgA] at h
  subst hD
  refine ⟨rfl, fun t ↦ Subtype.ext ?_⟩
  let k₀ : Fin d := ⟨0, hd⟩
  have hslice : ∀ (f : Fin n₁ → {D_B : Finset (Fin d → Fin n₂) // IsDiagonal D_B}),
      ((kronDiagLeft D_A₁ hA₁ f).filter fun γ ↦
        (finProdFinEquiv.symm (γ k₀)).1 = (diagEquiv D_A₁ hA₁ t).1 k₀).image
        (fun γ k ↦ (finProdFinEquiv.symm (γ k)).2) = (f t).1 := by
    intro f
    ext β; dsimp only [kronDiagLeft]
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨⟨p, rfl⟩, hp⟩, rfl⟩
      dsimp only at hp ⊢
      simp only [Equiv.symm_apply_apply] at hp ⊢
      have hpt : p.1 = t := by
        by_contra hne
        exact ((isDiagonal_iff D_A₁).mp hA₁).2
          (diagEquiv D_A₁ hA₁ p.1).1 (diagEquiv D_A₁ hA₁ p.1).2
          (diagEquiv D_A₁ hA₁ t).1 (diagEquiv D_A₁ hA₁ t).2
          (fun h ↦ hne ((diagEquiv D_A₁ hA₁).injective (Subtype.ext h))) k₀ hp
      subst hpt; exact (diagEquiv (f p.1).1 (f p.1).2 p.2).2
    · intro hβ
      refine ⟨_, ⟨⟨(t, (diagEquiv (f t).1 (f t).2).symm ⟨β, hβ⟩), rfl⟩, by dsimp only; simp⟩,
        funext fun k ↦ ?_⟩
      simp
  have h := congrArg (fun S : Finset (Fin d → Fin (n₁ * n₂)) ↦
    (S.filter fun γ ↦ (finProdFinEquiv.symm (γ k₀)).1 = (diagEquiv D_A₁ hA₁ t).1 k₀).image
      (fun γ k ↦ (finProdFinEquiv.symm (γ k)).2)) heq
  rwa [hslice, hslice] at h

lemma kronDiag_inclusion_exclusion_le {d n₁ n₂ : ℕ}
    (hd : 1 ≤ d) (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    (A : Hypermatrix d (Fin n₁) ℝ) (B : Hypermatrix d (Fin n₂) ℝ)
    (hwAB : ∀ D ∈ diagonals d (n₁ * n₂), 0 ≤ ∏ γ ∈ D, kroneckerProd A B γ) :
    (∑ D ∈ diagonals d n₁, (∏ α ∈ D, A α) ^ n₂) * B.permanent ^ n₁ +
      A.permanent ^ n₂ * (∑ D ∈ diagonals d n₂, (∏ β ∈ D, B β) ^ n₁) -
      (∑ D ∈ diagonals d n₁, (∏ α ∈ D, A α) ^ n₂) *
        (∑ D ∈ diagonals d n₂, (∏ β ∈ D, B β) ^ n₁) ≤
      (kroneckerProd A B).permanent := by
  classical
  let w {m : ℕ} (M : Hypermatrix d (Fin m) ℝ) (D : Finset (Fin d → Fin m)) : ℝ := ∏ α ∈ D, M α
  let Diag (m : ℕ) := {D : Finset (Fin d → Fin m) // IsDiagonal D}
  let φ₁ : (Σ _ : Diag n₁, (Fin n₁ → Diag n₂)) → Finset (Fin d → Fin (n₁ * n₂)) :=
    fun x ↦ kronDiagLeft x.1.1 x.1.2 x.2
  have hφ₁_inj : Function.Injective φ₁ := by
    rintro ⟨⟨D₁, h1⟩, f₁⟩ ⟨⟨D₂, h2⟩, f₂⟩ h
    obtain ⟨rfl, hf⟩ := kronDiagLeft_injective hd hn₂ h
    exact Sigma.ext rfl (heq_of_eq (funext hf))
  let S₁ : Finset (Finset (Fin d → Fin (n₁ * n₂))) := Finset.univ.image φ₁
  have hS₁_sub : S₁ ⊆ diagonals d (n₁ * n₂) := by
    intro D hD; rcases Finset.mem_image.mp hD with ⟨x, -, rfl⟩
    exact mem_diagonals_iff.mpr (kronDiagLeft_isDiagonal hd x.1.1 x.1.2 x.2)
  have hsumS₁ : ∑ D ∈ S₁, w (kroneckerProd A B) D =
      (∑ D ∈ diagonals d n₁, (∏ α ∈ D, A α) ^ n₂) * B.permanent ^ n₁ := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ hφ₁_inj h), Fintype.sum_sigma]
    have hps₁ : (∑ i : Fin n₁ → Diag n₂, ∏ t : Fin n₁, ∏ β ∈ (i t).1, B β) =
        ∏ _ : Fin n₁, ∑ y : Diag n₂, ∏ β ∈ y.1, B β :=
      (Fintype.prod_sum (fun (_ : Fin n₁) (y : Diag n₂) ↦ ∏ β ∈ y.1, B β)).symm
    simp_rw [φ₁, w, prod_kronDiagLeft hd, ← Finset.mul_sum, hps₁]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hdiag1 : (∑ x : Diag n₁, (∏ α ∈ x.1, A α) ^ n₂) =
        ∑ D ∈ diagonals d n₁, (∏ α ∈ D, A α) ^ n₂ :=
      Finset.sum_bij (fun x _ ↦ x.1) (fun x _ ↦ mem_diagonals_iff.mpr x.2)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun D hD ↦ ⟨⟨D, mem_diagonals_iff.mp hD⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
    have hdiag2 : (∑ y : Diag n₂, ∏ β ∈ y.1, B β) = B.permanent := by
      rw [permanent_def]
      exact Finset.sum_bij (fun y _ ↦ y.1) (fun y _ ↦ mem_diagonals_iff.mpr y.2)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun D hD ↦ ⟨⟨D, mem_diagonals_iff.mp hD⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
    rw [← Finset.sum_mul, hdiag1, hdiag2]
  let commD (D : Finset (Fin d → Fin (n₂ * n₁))) : Finset (Fin d → Fin (n₁ * n₂)) :=
    D.image fun γ k ↦ kroneckerCommEquiv n₂ n₁ (γ k)
  have hcommD_inj : Function.Injective commD := by
    intro D₁ D₂ h; ext γ
    have hmem := Finset.ext_iff.mp h (fun k ↦ kroneckerCommEquiv n₂ n₁ (γ k))
    simp only [commD, Finset.mem_image] at hmem
    constructor
    · intro hγ
      rcases hmem.mp ⟨γ, hγ, rfl⟩ with ⟨γ', hγ', heq⟩
      have : γ' = γ := funext fun k ↦ (kroneckerCommEquiv n₂ n₁).injective (congrFun heq k)
      rwa [← this]
    · intro hγ
      rcases hmem.mpr ⟨γ, hγ, rfl⟩ with ⟨γ', hγ', heq⟩
      have : γ' = γ := funext fun k ↦ (kroneckerCommEquiv n₂ n₁).injective (congrFun heq k)
      rwa [← this]
  have hw_comm : ∀ D : Finset (Fin d → Fin (n₂ * n₁)),
      w (kroneckerProd A B) (commD D) = w (kroneckerProd B A) D := by
    intro D; simp only [w, commD]
    rw [Finset.prod_image (fun γ₁ _ γ₂ _ h ↦ funext fun k ↦
      (kroneckerCommEquiv n₂ n₁).injective (congrFun h k))]
    refine Finset.prod_congr rfl fun γ _ ↦ ?_
    rw [kroneckerProd_comm_perm_hyperplanes]
    congr 1; funext k; exact (kroneckerCommEquiv n₂ n₁).symm_apply_apply (γ k)
  let φ₂ : (Σ _ : Diag n₂, (Fin n₂ → Diag n₁)) → Finset (Fin d → Fin (n₁ * n₂)) :=
    fun y ↦ commD (kronDiagLeft y.1.1 y.1.2 y.2)
  have hφ₂_inj : Function.Injective φ₂ := by
    rintro ⟨⟨D₁, h1⟩, g₁⟩ ⟨⟨D₂, h2⟩, g₂⟩ h
    obtain ⟨rfl, hg⟩ := kronDiagLeft_injective hd hn₁ (hcommD_inj h)
    exact Sigma.ext rfl (heq_of_eq (funext hg))
  let S₂ : Finset (Finset (Fin d → Fin (n₁ * n₂))) := Finset.univ.image φ₂
  have hS₂_sub : S₂ ⊆ diagonals d (n₁ * n₂) := by
    intro D hD; rcases Finset.mem_image.mp hD with ⟨y, -, rfl⟩
    refine mem_diagonals_iff.mpr ((isDiagonal_iff _).mpr ⟨?_, ?_⟩)
    · rw [Finset.card_image_of_injective _ (fun _ _ h ↦ funext fun k ↦
        (kroneckerCommEquiv n₂ n₁).injective (congrFun h k)),
        ((isDiagonal_iff _).mp (kronDiagLeft_isDiagonal hd y.1.1 y.1.2 y.2)).1, Nat.mul_comm]
    · intro γ₁ hγ₁ γ₂ hγ₂ hne k
      rcases Finset.mem_image.mp hγ₁ with ⟨δ₁, hδ₁, rfl⟩
      rcases Finset.mem_image.mp hγ₂ with ⟨δ₂, hδ₂, rfl⟩
      intro hk
      exact ((isDiagonal_iff _).mp (kronDiagLeft_isDiagonal hd y.1.1 y.1.2 y.2)).2
        δ₁ hδ₁ δ₂ hδ₂ (fun h ↦ hne (by subst h; rfl)) k
        ((kroneckerCommEquiv n₂ n₁).injective hk)
  have hsumS₂ : ∑ D ∈ S₂, w (kroneckerProd A B) D =
      A.permanent ^ n₂ * (∑ D ∈ diagonals d n₂, (∏ β ∈ D, B β) ^ n₁) := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ hφ₂_inj h), Fintype.sum_sigma]
    have hps₂ : (∑ i : Fin n₂ → Diag n₁, ∏ t : Fin n₂, ∏ α ∈ (i t).1, A α) =
        ∏ _ : Fin n₂, ∑ x : Diag n₁, ∏ α ∈ x.1, A α :=
      (Fintype.prod_sum (fun (_ : Fin n₂) (x : Diag n₁) ↦ ∏ α ∈ x.1, A α)).symm
    simp_rw [φ₂, hw_comm, w, prod_kronDiagLeft hd, ← Finset.mul_sum, hps₂]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hdiag1 : (∑ x : Diag n₁, ∏ α ∈ x.1, A α) = A.permanent := by
      rw [permanent_def]
      exact Finset.sum_bij (fun x _ ↦ x.1) (fun x _ ↦ mem_diagonals_iff.mpr x.2)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun D hD ↦ ⟨⟨D, mem_diagonals_iff.mp hD⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
    have hdiag2 : (∑ y : Diag n₂, (∏ β ∈ y.1, B β) ^ n₁) =
        ∑ D ∈ diagonals d n₂, (∏ β ∈ D, B β) ^ n₁ :=
      Finset.sum_bij (fun y _ ↦ y.1) (fun y _ ↦ mem_diagonals_iff.mpr y.2)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun D hD ↦ ⟨⟨D, mem_diagonals_iff.mp hD⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
    rw [← Finset.sum_mul, hdiag1, hdiag2, mul_comm]
  let φ₁₂ : Diag n₁ × Diag n₂ → Finset (Fin d → Fin (n₁ * n₂)) :=
    fun p ↦ kronDiagLeft p.1.1 p.1.2 (fun _ ↦ p.2)
  have hφ₁₂_inj : Function.Injective φ₁₂ := by
    rintro ⟨⟨D₁, h1⟩, ⟨E₁, k1⟩⟩ ⟨⟨D₂, h2⟩, ⟨E₂, k2⟩⟩ h
    obtain ⟨rfl, hf⟩ := kronDiagLeft_injective hd hn₂ h
    exact Prod.ext rfl (hf ⟨0, hn₁⟩)
  have hcomm_kron : ∀ (x : Diag n₁) (y : Diag n₂),
      commD (kronDiagLeft y.1 y.2 (fun _ ↦ x)) = kronDiagLeft x.1 x.2 (fun _ ↦ y) := by
    intro x y; ext γ
    dsimp only [commD, kronDiagLeft]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨⟨r, t⟩, rfl⟩, rfl⟩
      refine ⟨(t, r), funext fun k ↦ ?_⟩
      simp [kroneckerCommEquiv_apply]
    · rintro ⟨⟨t, r⟩, rfl⟩
      refine ⟨_, ⟨(r, t), rfl⟩, funext fun k ↦ ?_⟩
      simp [kroneckerCommEquiv_apply]
  have hinter : S₁ ∩ S₂ = Finset.univ.image φ₁₂ := by
    ext D; simp only [Finset.mem_inter, S₁, S₂, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨⟨x, f⟩, rfl⟩, ⟨⟨y, g⟩, hEq⟩⟩
      refine ⟨(x, y), ?_⟩
      have hf_eq : f = fun _ ↦ y := by
        funext t
        apply Subtype.ext
        refine Finset.eq_of_subset_of_card_le (fun β hβ ↦ ?_) ?_
        · have hmem : (fun k ↦ finProdFinEquiv ((diagEquiv x.1 x.2 t).1 k, β k)) ∈ φ₁ ⟨x, f⟩ := by
            refine Finset.mem_image.mpr
              ⟨(t, (diagEquiv (f t).1 (f t).2).symm ⟨β, hβ⟩), Finset.mem_univ _, funext fun k ↦ ?_⟩
            simp
          rw [← hEq] at hmem
          dsimp only [φ₂, commD] at hmem
          rcases Finset.mem_image.mp hmem with ⟨δ, hδ, hδ_eq⟩
          rcases Finset.mem_image.mp hδ with ⟨⟨r, s⟩, -, rfl⟩
          convert (diagEquiv y.1 y.2 r).2
          funext k
          have hk := congrFun hδ_eq k
          dsimp only at hk
          simp only [kroneckerCommEquiv_apply, Equiv.symm_apply_apply] at hk
          exact (Prod.ext_iff.mp (finProdFinEquiv.injective hk)).2.symm
        · rw [((isDiagonal_iff (f t).1).mp (f t).2).1, ((isDiagonal_iff y.1).mp y.2).1]
      rw [hf_eq]
    · rintro ⟨⟨x, y⟩, rfl⟩
      exact ⟨⟨⟨x, fun _ ↦ y⟩, rfl⟩, ⟨⟨y, fun _ ↦ x⟩, hcomm_kron x y⟩⟩
  have hsumS₁₂ : ∑ D ∈ S₁ ∩ S₂, w (kroneckerProd A B) D =
      (∑ D ∈ diagonals d n₁, (∏ α ∈ D, A α) ^ n₂) *
        (∑ D ∈ diagonals d n₂, (∏ β ∈ D, B β) ^ n₁) := by
    rw [hinter, Finset.sum_image (fun _ _ _ _ h ↦ hφ₁₂_inj h), Fintype.sum_prod_type]
    simp_rw [φ₁₂, w, prod_kronDiagLeft hd, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Finset.mul_sum, ← Finset.sum_mul]
    congr 1
    · exact Finset.sum_bij (fun x _ ↦ x.1) (fun x _ ↦ mem_diagonals_iff.mpr x.2)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun D hD ↦ ⟨⟨D, mem_diagonals_iff.mp hD⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
    · exact Finset.sum_bij (fun y _ ↦ y.1) (fun y _ ↦ mem_diagonals_iff.mpr y.2)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun D hD ↦ ⟨⟨D, mem_diagonals_iff.mp hD⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  have hunion_le : ∑ D ∈ S₁ ∪ S₂, w (kroneckerProd A B) D ≤ (kroneckerProd A B).permanent := by
    rw [permanent_def]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset hS₁_sub hS₂_sub)
      fun D hD _ ↦ hwAB D hD
  have hinc := Finset.sum_union_inter (s₁ := S₁) (s₂ := S₂) (f := w (kroneckerProd A B))
  linarith

end Papers.arxiv_2303_17278
