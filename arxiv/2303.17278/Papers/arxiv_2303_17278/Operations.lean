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

public import Papers.arxiv_2303_17278.OperationsProdAux

/-!
# Operations on Multidimensional Matrices

Formalization of Section 1 (basic definitions) and Section 2 (operations on multidimensional
matrices and Propositions 1–8) of A. A. Taranenko, *Products of multidimensional matrices,
stochastic matrices, and permanents* (`arXiv:2303.17278`), built on `Hypermatrix` and
`IsKStochastic` / `IsPolystochastic` under standard Lean axioms.

## Main declarations

* `concatIdx`, `equivAppend`, `transpose`, `permHyperplanes`, `IsEquiv`, `outerProd`,
  `kroneckerProd`, `contract`, `contract₂`, `project`, `project₂`, `uniformMatrix`: basic
  multidimensional matrix operations and Propositions 1–5 (re-exported from `OperationsAux`).
* `dotProdAt`, `dotProd`, `multiDotProd`, `multiDotProd_two_eq_dotProd`, `eyeMatrix`,
  `dotProd_assoc`, `dotProd_assoc_counterexample`, `add_dotProd`, `dotProd_add`,
  `dotProd_right_add_paper_typo_counterexample`, `smul_dotProd`, `dotProd_smul`,
  `dotProd_eyeMatrix`, `eyeMatrix_dotProd`, `dotProd_not_comm_equiv`: `(i, j)`-dot product,
  standard dot product, `S`-dot product, Proposition 6, non-commutativity up to equivalence, and
  counterexamples to the `d₂ = 1` associativity edge case and the paper's typographical `AB + BC`
  right-distributivity formula.
* `circleProd`, `circleProd_assoc`, `add_circleProd`, `circleProd_add_of_dim_two`,
  `smul_circleProd`, `circleProd_smul`: circle product and Proposition 7.
* `outerProd_kroneckerProd`, `contract_outerProd_left`, `project_outerProd_left`,
  `dotProdAt_outerProd_right`, `prop8_item4_counterexample`, `prop8_item4_dim_mismatch`,
  `contract_kroneckerProd`, `project_kroneckerProd`, `kroneckerProd_dotProd`,
  `project_contract_comm`, `contract_dotProd_left`, `project_dotProd_left`: all 10 interrelations
  of Proposition 8, including the corrected form, counterexample, and dimension mismatch for
  item 4.
-/

@[expose] public section

namespace Papers.arxiv_2303_17278

open Hypermatrix (allOnesTensor allOnesTensor_apply unitTensor unitTensor_apply_of_pos)

/-! ### Section 2.5: Dot product and Proposition 6 -/

section DotProduct

/-- Insert value `k` at coordinate `i : Fin m` of a `(m - 1)`-tuple `α`. -/
def insertCoord {m n : ℕ} (i : Fin m) (k : Fin n) (α : Fin (m - 1) → Fin n) : Fin m → Fin n :=
  splitInsert {i} (fun _ ↦ k) (α ∘ finCongr (by simp))

@[simp, grind =]
theorem insertCoord_apply_self {m n : ℕ} (i : Fin m) (k : Fin n) (α : Fin (m - 1) → Fin n) :
    insertCoord i k α i = k :=
  splitInsert_apply_of_mem {i} _ _ (Finset.mem_singleton_self i)

@[grind =]
theorem insertCoord_snoc {m n : ℕ} (α : Fin m → Fin n) (k : Fin n) :
    insertCoord (Fin.last m) k (α ∘ finCongr (by simp)) = Fin.snoc α k := by
  funext l
  refine Fin.lastCases ?_ (fun j ↦ ?_) l
  · simp [insertCoord]
  · rw [Fin.snoc_castSucc]
    exact splitInsert_apply_of_orderIso {Fin.last m} (by simp) Fin.castSucc
      (fun _ _ h ↦ Fin.castSucc_lt_castSucc_iff.mpr h)
      (fun r ↦ by simp [Fin.ext_iff, Nat.ne_of_lt r.2]) _ _ j

@[grind =]
theorem insertCoord_cons {m n : ℕ} (k : Fin n) (β : Fin m → Fin n) :
    insertCoord (0 : Fin (m + 1)) k (β ∘ finCongr (by simp)) = Fin.cons k β := by
  funext l
  refine Fin.cases ?_ (fun j ↦ ?_) l
  · simp [insertCoord]
  · rw [Fin.cons_succ]
    exact splitInsert_apply_of_orderIso {(0 : Fin (m + 1))} (by simp) Fin.succ
      (fun _ _ h ↦ Fin.succ_lt_succ_iff.mpr h)
      (fun r ↦ by simp [Fin.succ_ne_zero]) _ _ j

/-- Pair `{Fin.castAdd d₂ i, Fin.natAdd d₁ j}` of contracted coordinates in `Fin (d₁ + d₂)`. -/
def dotProdPair {d₁ d₂ : ℕ} (i : Fin d₁) (j : Fin d₂) : Finset (Fin (d₁ + d₂)) :=
  {Fin.castAdd d₂ i, Fin.natAdd d₁ j}

@[simp, grind =]
theorem card_dotProdPair {d₁ d₂ : ℕ} (i : Fin d₁) (j : Fin d₂) :
    (dotProdPair i j).card = 2 := by
  rw [dotProdPair, Finset.card_pair]
  intro h
  have hval := congrArg Fin.val h; simp at hval; omega

/-- The `(i, j)`-dot product `A ·_{i,j} B`, defined as the `{i, d₁ + j}`-contraction of `A × B`. -/
def dotProdAt {d₁ d₂ n : ℕ} {R : Type*} [CommSemiring R]
    (i : Fin d₁) (j : Fin d₂) (A : Hypermatrix d₁ (Fin n) R) (B : Hypermatrix d₂ (Fin n) R) :
    Hypermatrix (d₁ + d₂ - 2) (Fin n) R :=
  fun γ ↦ contract (dotProdPair i j) (outerProd A B)
    (γ ∘ finCongr (by rw [card_dotProdPair i j]))

theorem dotProdAt_def {d₁ d₂ n : ℕ} {R : Type*} [CommSemiring R]
    (i : Fin d₁) (j : Fin d₂) (A : Hypermatrix d₁ (Fin n) R) (B : Hypermatrix d₂ (Fin n) R) :
    dotProdAt i j A B =
      fun γ ↦ contract (dotProdPair i j) (outerProd A B)
        (γ ∘ finCongr (by rw [card_dotProdPair i j])) := rfl

private lemma splitInsert_dotProdPair_eq {d₁ d₂ n : ℕ} (i : Fin d₁) (j : Fin d₂) (k : Fin n)
    (α : Fin (d₁ - 1) → Fin n) (β : Fin (d₂ - 1) → Fin n) :
    splitInsert (dotProdPair i j) (fun _ ↦ k)
      (concatIdx α β ∘ finCongr (by
        have := i.2; have := j.2; rw [card_dotProdPair i j]; omega)) =
    concatIdx (insertCoord i k α) (insertCoord j k β) := by
  have hd₁ : 1 ≤ d₁ := by have := i.2; omega
  have hd₂ : 1 ≤ d₂ := by have := j.2; omega
  let f : Fin ((d₁ - 1) + (d₂ - 1)) → Fin (d₁ + d₂) :=
    Fin.addCases
      (fun a ↦ Fin.castAdd d₂ (complOrderIso {i} (finCongr (by simp) a)).1)
      (fun b ↦ Fin.natAdd d₁ (complOrderIso {j} (finCongr (by simp) b)).1)
  have hf_mono : StrictMono f := by
    intro a b hab
    revert hab
    refine Fin.addCases (fun a₁ ↦ Fin.addCases (fun b₁ ↦ ?_) (fun _ ↦ ?_) b)
      (fun a₂ ↦ Fin.addCases (fun b₁ ↦ ?_) (fun b₂ ↦ ?_) b) a
    · intro hab
      simp only [f, Fin.addCases_left, Fin.lt_def, Fin.val_castAdd] at hab ⊢
      exact (complOrderIso {i}).lt_iff_lt.mpr hab
    · intro _
      simp only [f, Fin.addCases_left, Fin.addCases_right, Fin.lt_def, Fin.val_castAdd,
        Fin.val_natAdd]; omega
    · intro hab
      simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd] at hab
      have := b₁.2; omega
    · intro hab
      simp only [f, Fin.addCases_right, Fin.lt_def, Fin.val_natAdd]
      simp only [Fin.lt_def, Fin.val_natAdd] at hab
      have ha₂b₂ : (finCongr (by simp) a₂ : Fin (complFinset {j}).card) <
          finCongr (by simp) b₂ := by
        simp only [Fin.lt_def, finCongr_apply, Fin.val_cast]; omega
      have hlt := (complOrderIso {j}).lt_iff_lt.mpr ha₂b₂
      exact Nat.add_lt_add_left (Fin.lt_def.mp hlt) d₁
  have hf_mem : ∀ r, f r ∈ complFinset (dotProdPair i j) := by
    intro r
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) r
    · simp only [f, Fin.addCases_left, mem_complFinset_iff, dotProdPair, Finset.mem_insert,
        Finset.mem_singleton, not_or]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have h2 := mem_complFinset_iff.mp (complOrderIso {i} (finCongr (by simp) a)).2
        have hi : (complOrderIso {i} (finCongr (by simp) a)).1 = i :=
          Fin.ext (by simpa using congrArg Fin.val h)
        rw [hi] at h2; exact h2 (Finset.mem_singleton_self i)
      · have hval := congrArg Fin.val h; simp at hval; omega
    · simp only [f, Fin.addCases_right, mem_complFinset_iff, dotProdPair, Finset.mem_insert,
        Finset.mem_singleton, not_or]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have hval := congrArg Fin.val h; simp at hval; omega
      · have h2 := mem_complFinset_iff.mp (complOrderIso {j} (finCongr (by simp) b)).2
        have hj : (complOrderIso {j} (finCongr (by simp) b)).1 = j :=
          Fin.ext (by simpa using congrArg Fin.val h)
        rw [hj] at h2; exact h2 (Finset.mem_singleton_self j)
  funext l
  refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) l
  · rw [concatIdx_apply_castAdd]
    by_cases hai : a = i
    · subst hai; rw [insertCoord_apply_self, splitInsert_apply_of_mem]; simp [dotProdPair]
    · have ha : a ∈ complFinset {i} := by simpa using hai
      let m := (complOrderIso {i}).symm ⟨a, ha⟩
      have ha_eq : a = (complOrderIso {i} m).1 :=
        (complOrderIso_symm_val {i} (by simpa using hai)).symm
      rw [ha_eq, insertCoord, splitInsert_apply_complOrderIso]
      have h1 := splitInsert_apply_of_orderIso (dotProdPair i j)
        (by rw [card_dotProdPair i j]; omega) f hf_mono hf_mem
        (fun _ ↦ k) (concatIdx α β ∘ finCongr (by
          have := i.2; have := j.2; rw [card_dotProdPair i j]; omega))
        (Fin.castAdd (d₂ - 1) (finCongr (by simp) m))
      simpa [f, finCongr_apply] using h1
  · rw [concatIdx_apply_natAdd]
    by_cases hbj : b = j
    · subst hbj; rw [insertCoord_apply_self, splitInsert_apply_of_mem]; simp [dotProdPair]
    · have hb : b ∈ complFinset {j} := by simpa using hbj
      let m := (complOrderIso {j}).symm ⟨b, hb⟩
      have hb_eq : b = (complOrderIso {j} m).1 :=
        (complOrderIso_symm_val {j} (by simpa using hbj)).symm
      rw [hb_eq, insertCoord, splitInsert_apply_complOrderIso]
      have h1 := splitInsert_apply_of_orderIso (dotProdPair i j)
        (by rw [card_dotProdPair i j]; omega) f hf_mono hf_mem
        (fun _ ↦ k) (concatIdx α β ∘ finCongr (by
          have := i.2; have := j.2; rw [card_dotProdPair i j]; omega))
        (Fin.natAdd (d₁ - 1) (finCongr (by simp) m))
      simpa [f, finCongr_apply] using h1

private theorem comp_finCongr_comp {α : Type*} {n₁ n₂ n₃ : ℕ} (f : Fin n₁ → α)
    (h₁ : n₂ = n₁) (h₂ : n₃ = n₂) :
    (f ∘ finCongr h₁) ∘ finCongr h₂ = f ∘ finCongr (h₂.trans h₁) :=
  funext fun _ ↦ rfl

/-- Explicit entry formula for the `(i, j)`-dot product `dotProdAt i j A B`. -/
theorem dotProdAt_apply {d₁ d₂ n : ℕ} {R : Type*} [CommSemiring R]
    (i : Fin d₁) (j : Fin d₂) (A : Hypermatrix d₁ (Fin n) R) (B : Hypermatrix d₂ (Fin n) R)
    (α : Fin (d₁ - 1) → Fin n) (β : Fin (d₂ - 1) → Fin n) :
    dotProdAt i j A B (concatIdx α β ∘ finCongr (by
      have := i.2; have := j.2; omega)) =
      ∑ k : Fin n, A (insertCoord i k α) * B (insertCoord j k β) := by
  simp only [dotProdAt_def, contract_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [comp_finCongr_comp, splitInsert_dotProdPair_eq, outerProd_apply_concatIdx]

/-- Standard dot product `A · B = A ·_{d₁, 1} B` (`0` when `d₁ = 0` or `d₂ = 0`). -/
def dotProd {d₁ d₂ n : ℕ} {R : Type*} [CommSemiring R]
    (A : Hypermatrix d₁ (Fin n) R) (B : Hypermatrix d₂ (Fin n) R) :
    Hypermatrix (d₁ + d₂ - 2) (Fin n) R :=
  if h : 1 ≤ d₁ ∧ 1 ≤ d₂ then
    dotProdAt ⟨d₁ - 1, by omega⟩ ⟨0, by omega⟩ A B
  else 0

theorem dotProd_def {d₁ d₂ n : ℕ} {R : Type*} [CommSemiring R]
    (A : Hypermatrix d₁ (Fin n) R) (B : Hypermatrix d₂ (Fin n) R) :
    dotProd A B =
      if h : 1 ≤ d₁ ∧ 1 ≤ d₂ then
        dotProdAt ⟨d₁ - 1, by omega⟩ ⟨0, by omega⟩ A B
      else 0 := rfl

@[simp, grind =]
theorem dotProd_apply {m₁ m₂ n : ℕ} {R : Type*} [CommSemiring R]
    (A : Hypermatrix (m₁ + 1) (Fin n) R) (B : Hypermatrix (m₂ + 1) (Fin n) R)
    (α : Fin m₁ → Fin n) (β : Fin m₂ → Fin n) :
    dotProd A B (Fin.append α β ∘ finCongr (by omega)) =
      ∑ k : Fin n, A (Fin.snoc α k) * B (Fin.cons k β) := by
  rw [dotProd_def]
  split_ifs with h
  swap
  · exact absurd ⟨Nat.succ_pos m₁, Nat.succ_pos m₂⟩ h
  let i₀ : Fin (m₁ + 1) := ⟨m₁, Nat.lt_succ_self m₁⟩
  let j₀ : Fin (m₂ + 1) := 0
  let α' : Fin ((m₁ + 1) - 1) → Fin n := α ∘ finCongr (by simp)
  let β' : Fin ((m₂ + 1) - 1) → Fin n := β ∘ finCongr (by simp)
  have h := dotProdAt_apply i₀ j₀ A B α' β'
  have harg : ∀ (h₁ : (m₁ + 1) + (m₂ + 1) - 2 = ((m₁ + 1) - 1) + ((m₂ + 1) - 1))
      (h₂ : (m₁ + 1) + (m₂ + 1) - 2 = m₁ + m₂),
      concatIdx α' β' ∘ finCongr h₁ = Fin.append α β ∘ finCongr h₂ := by
    intro h₁ _
    funext l
    simp only [Function.comp_apply, concatIdx_def, finCongr_apply, α', β']
    by_cases hlt : l.1 < m₁
    · have hl₁ : Fin.cast h₁ l = Fin.castAdd ((m₂ + 1) - 1) ⟨l.1, by omega⟩ := Fin.ext rfl
      rw [hl₁, Fin.append_left]
      change (α ∘ finCongr (by simp)) ⟨l.1, by omega⟩ = Fin.append α β (Fin.castAdd m₂ ⟨l.1, hlt⟩)
      rw [Fin.append_left]
      simp only [Function.comp_apply, finCongr_apply]; congr 1
    · have hl₁ : Fin.cast h₁ l =
          Fin.natAdd ((m₁ + 1) - 1) ⟨l.1 - ((m₁ + 1) - 1), by omega⟩ := Fin.ext (by simp; omega)
      rw [hl₁, Fin.append_right]
      change (β ∘ finCongr (by simp)) ⟨l.1 - ((m₁ + 1) - 1), by omega⟩ =
        Fin.append α β (Fin.natAdd m₁ ⟨l.1 - m₁, by omega⟩)
      rw [Fin.append_right]
      simp only [Function.comp_apply, finCongr_apply]
      congr 1
  rw [harg (by have := i₀.2; have := j₀.2; omega) (by omega)] at h
  have hi₀ : i₀ = Fin.last m₁ := Fin.ext rfl
  exact Eq.trans h (Finset.sum_congr rfl fun k _ ↦ by rw [hi₀, insertCoord_snoc, insertCoord_cons])

theorem dotProd_apply_of_pos {d₁ d₂ n : ℕ} {R : Type*} [CommSemiring R]
    (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (A : Hypermatrix d₁ (Fin n) R) (B : Hypermatrix d₂ (Fin n) R)
    (γ : Fin (d₁ + d₂ - 2) → Fin n) :
    dotProd A B γ =
      ∑ k : Fin n,
        A (Fin.snoc (fun i : Fin (d₁ - 1) ↦ γ ⟨i.1, by omega⟩) k ∘ finCongr (by omega)) *
        B (Fin.cons k (fun j : Fin (d₂ - 1) ↦ γ ⟨(d₁ - 1) + j.1, by omega⟩) ∘
          finCongr (by omega)) := by
  obtain ⟨m₁, rfl⟩ := Nat.exists_eq_add_of_le' hd₁
  obtain ⟨m₂, rfl⟩ := Nat.exists_eq_add_of_le' hd₂
  let α : Fin m₁ → Fin n := fun i ↦ γ ⟨i.1, by omega⟩
  let β : Fin m₂ → Fin n := fun j ↦ γ ⟨m₁ + j.1, by omega⟩
  have hγ : γ = Fin.append α β ∘ finCongr (by omega) := by
    funext l
    simp only [Function.comp_apply, finCongr_apply]
    by_cases hlt : l.1 < m₁
    · have hl : (Fin.cast (by omega) l : Fin (m₁ + m₂)) =
          Fin.castAdd m₂ ⟨l.1, hlt⟩ := Fin.ext rfl
      rw [hl, Fin.append_left]
    · have hl : (Fin.cast (by omega) l : Fin (m₁ + m₂)) =
          Fin.natAdd m₁ ⟨l.1 - m₁, by omega⟩ := Fin.ext (by simp; omega)
      rw [hl, Fin.append_right]
      simp only [β, Nat.add_sub_cancel' (Nat.not_lt.mp hlt)]
  rw [hγ, dotProd_apply A B α β]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 2
  · change Fin.snoc (α := fun _ ↦ Fin n) (fun i : Fin m₁ ↦ γ ⟨i.1, by omega⟩) k =
      Fin.snoc (α := fun _ ↦ Fin n) (fun i : Fin m₁ ↦ Fin.append α β
        (Fin.cast (by omega : m₁ + 1 + (m₂ + 1) - 2 = m₁ + m₂) ⟨i.1, by omega⟩)) k
    congr 2; funext i
    simp only [α]
    have hlt : (Fin.cast (by omega : m₁ + 1 + (m₂ + 1) - 2 = m₁ + m₂)
        (⟨i.1, by omega⟩ : Fin (m₁ + 1 + (m₂ + 1) - 2))) =
        Fin.castAdd m₂ i := Fin.ext rfl
    rw [hlt, Fin.append_left]
  · change Fin.cons (α := fun _ ↦ Fin n) k (fun j : Fin m₂ ↦ γ ⟨m₁ + j.1, by omega⟩) =
      Fin.cons (α := fun _ ↦ Fin n) k (fun j : Fin m₂ ↦ Fin.append α β
        (Fin.cast (by omega : m₁ + 1 + (m₂ + 1) - 2 = m₁ + m₂) ⟨m₁ + j.1, by omega⟩))
    congr 2; funext j
    simp only [β]
    have hge : (Fin.cast (by omega : m₁ + 1 + (m₂ + 1) - 2 = m₁ + m₂)
        (⟨m₁ + j.1, by omega⟩ : Fin (m₁ + 1 + (m₂ + 1) - 2))) =
        Fin.natAdd m₁ j := Fin.ext (by simp)
    rw [hge, Fin.append_right]

/-- Multi-matrix outer product `A^1 × ... × A^l` indexed via `finSigmaFinEquiv`. -/
def multiOuterProd {l n : ℕ} {R : Type*} [CommMonoid R] {d : Fin l → ℕ}
    (A : (m : Fin l) → Hypermatrix (d m) (Fin n) R) :
    Hypermatrix (∑ m : Fin l, d m) (Fin n) R :=
  fun γ ↦ ∏ m : Fin l, A m (fun j : Fin (d m) ↦ γ (finSigmaFinEquiv ⟨m, j⟩))

/-- Contracted coordinate subset `{i_1, d_1 + i_2, ...}` for `multiDotProd`. -/
def multiDotIdxSet {l : ℕ} {d : Fin l → ℕ} (idx : (m : Fin l) → Fin (d m)) :
    Finset (Fin (∑ m : Fin l, d m)) :=
  Finset.univ.image fun m : Fin l ↦ finSigmaFinEquiv ⟨m, idx m⟩

@[simp, grind =]
theorem card_multiDotIdxSet {l : ℕ} {d : Fin l → ℕ} (idx : (m : Fin l) → Fin (d m)) :
    (multiDotIdxSet idx).card = l := by
  rw [multiDotIdxSet, Finset.card_image_of_injective _ (fun _ _ h ↦
    (Sigma.mk.inj_iff.mp (finSigmaFinEquiv.injective h)).1), Finset.card_univ, Fintype.card_fin]

/-- Multi-matrix `S`-dot product `[A^1_{i_1}, ..., A^l_{i_l}]`. -/
def multiDotProd {l n : ℕ} {R : Type*} [CommSemiring R] {d : Fin l → ℕ}
    (A : (m : Fin l) → Hypermatrix (d m) (Fin n) R)
    (idx : (m : Fin l) → Fin (d m)) :
    Hypermatrix ((∑ m : Fin l, d m) - l) (Fin n) R :=
  fun γ ↦ contract (multiDotIdxSet idx) (multiOuterProd A)
    (γ ∘ finCongr (by rw [card_multiDotIdxSet idx]))

/-- The standard dot product `A · B` of `2`-dimensional matrices coincides with the `2`-factor
`S`-dot product `[A_2, B_1]`. -/
theorem multiDotProd_two_eq_dotProd {n : ℕ} {R : Type*} [CommSemiring R]
    (A B : Hypermatrix 2 (Fin n) R) :
    multiDotProd (l := 2) (d := ![2, 2])
      (Fin.cases A (Fin.cases B finZeroElim))
      (Fin.cases (1 : Fin 2) (Fin.cases (0 : Fin 2) finZeroElim)) = dotProd A B := by
  have hS : multiDotIdxSet (d := ![2, 2])
      (Fin.cases (1 : Fin 2) (Fin.cases (0 : Fin 2) finZeroElim)) =
      dotProdPair (1 : Fin 2) (0 : Fin 2) := by
    rw [multiDotIdxSet, dotProdPair]
    calc Finset.image _ Finset.univ
        = Finset.image _ ({0, 1} : Finset (Fin 2)) := congrArg _ (by decide)
      _ = _ := by rw [Finset.image_insert, Finset.image_singleton]; rfl
  have hM : multiOuterProd (d := ![2, 2])
      (Fin.cases A (Fin.cases B finZeroElim)) = outerProd A B := by
    funext δ
    simp only [multiOuterProd, Fin.prod_univ_two]
    change A _ * B _ = A _ * B _
    refine congr (congrArg HMul.hMul ?_) ?_
    · congr 1; funext j; fin_cases j <;> rfl
    · congr 1
  funext γ
  simp only [multiDotProd, dotProd_def, dotProdAt_def, hM]
  split_ifs with h
  · have hcongr : ∀ (S₁ S₂ : Finset (Fin 4)), S₁ = S₂ →
        ∀ (h₁ : 4 - S₁.card = 2) (h₂ : 4 - S₂.card = 2),
        contract S₁ (outerProd A B) (γ ∘ finCongr h₁) =
          contract S₂ (outerProd A B) (γ ∘ finCongr h₂) := by
      rintro S _ rfl _ _; rfl
    exact hcongr _ _ hS _ _
  · exact absurd ⟨by decide, by decide⟩ h

/-- **Proposition 6(1)**: Associativity `(A · B) · C = A · (B · C)` when `d₁ ≥ 1`, `d₂ ≥ 2`,
`d₃ ≥ 1`. -/
theorem dotProd_assoc {d₁ d₂ d₃ n : ℕ} {R : Type*} [CommSemiring R]
    (hd₁ : 1 ≤ d₁) (hd₂ : 2 ≤ d₂) (hd₃ : 1 ≤ d₃)
    (A : Hypermatrix d₁ (Fin n) R) (B : Hypermatrix d₂ (Fin n) R)
    (C : Hypermatrix d₃ (Fin n) R)
    (γ : Fin (d₁ + (d₂ + d₃ - 2) - 2) → Fin n) :
    dotProd (dotProd A B) C (γ ∘ finCongr (by omega)) = dotProd A (dotProd B C) γ := by
  rw [dotProd_apply_of_pos (by omega) hd₃, dotProd_apply_of_pos hd₁ (by omega)]
  simp_rw [dotProd_apply_of_pos hd₁ (by omega : 1 ≤ d₂),
    dotProd_apply_of_pos (by omega : 1 ≤ d₂) hd₃, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ ?_
  rw [mul_assoc]
  congr 1
  · congr 1; funext a
    simp only [Function.comp_apply, finCongr_apply]
    obtain ⟨a', ha⟩ : ∃ a' : Fin ((d₁ - 1) + 1),
        Fin.cast (by omega : d₁ = (d₁ - 1) + 1) a = a' :=
      ⟨⟨a.1, by omega⟩, Fin.ext rfl⟩
    rw [ha]
    refine Fin.lastCases ?_ (fun i ↦ ?_) a'
    · simp only [Fin.snoc_last]
    · simp only [Fin.snoc_castSucc]
      have hi : (Fin.cast (by omega : d₁ + d₂ - 2 = (d₁ + d₂ - 2 - 1) + 1)
          (⟨i.1, by omega⟩ : Fin (d₁ + d₂ - 2))) =
          (⟨i.1, by omega⟩ : Fin (d₁ + d₂ - 2 - 1)).castSucc := Fin.ext rfl
      rw [hi, Fin.snoc_castSucc]
      congr 1
  · congr 1
    · congr 1; funext b
      simp only [Function.comp_apply, finCongr_apply]
      obtain ⟨b', hb⟩ : ∃ b' : Fin ((d₂ - 1) + 1),
          Fin.cast (by omega : d₂ = (d₂ - 1) + 1) b = b' :=
        ⟨⟨b.1, by omega⟩, Fin.ext rfl⟩
      rw [hb]
      refine Fin.cases ?_ (fun j ↦ ?_) b'
      · simp only [Fin.cons_zero]
        have hcast0 : (0 : Fin ((d₂ - 1) + 1)) =
            (⟨0, by omega⟩ : Fin (d₂ - 1)).castSucc := Fin.ext rfl
        rw [hcast0, Fin.snoc_castSucc, ← Fin.cons_zero (α := fun _ ↦ Fin n) k₁ _]
        refine congrArg _ (Fin.ext rfl)
      · simp only [Fin.cons_succ]
        obtain ⟨j', hj⟩ : ∃ j' : Fin ((d₂ - 2) + 1), j = ⟨j'.1, by omega⟩ :=
          ⟨⟨j.1, by omega⟩, Fin.ext rfl⟩
        rw [hj]
        refine Fin.lastCases ?_ (fun l ↦ ?_) j'
        · have hj1 : (Fin.cast (by omega : d₁ + d₂ - 2 = (d₁ + d₂ - 2 - 1) + 1)
              (⟨d₁ - 1 + (Fin.last (d₂ - 2)).1, by omega⟩ : Fin (d₁ + d₂ - 2))) =
              Fin.last (d₁ + d₂ - 2 - 1) := Fin.ext (by simp; omega)
          have hj2 : (⟨(Fin.last (d₂ - 2)).1, by omega⟩ : Fin (d₂ - 1)).succ =
              Fin.last (d₂ - 1) := Fin.ext (by simp; omega)
          rw [hj1, hj2, Fin.snoc_last, Fin.snoc_last]
        · have hj1 : (Fin.cast (by omega : d₁ + d₂ - 2 = (d₁ + d₂ - 2 - 1) + 1)
              (⟨d₁ - 1 + (Fin.castSucc l).1, by omega⟩ : Fin (d₁ + d₂ - 2))) =
              (⟨d₁ - 1 + l.1, by omega⟩ : Fin (d₁ + d₂ - 2 - 1)).castSucc := Fin.ext rfl
          have hj2 : (⟨(Fin.castSucc l).1, by omega⟩ : Fin (d₂ - 1)).succ =
              (⟨l.1 + 1, by omega⟩ : Fin (d₂ - 1)).castSucc := Fin.ext rfl
          rw [hj1, hj2, Fin.snoc_castSucc, Fin.snoc_castSucc]
          refine congrArg _ (Fin.ext rfl)
    · congr 1; funext c
      simp only [Function.comp_apply, finCongr_apply]
      obtain ⟨c', hc⟩ : ∃ c' : Fin ((d₃ - 1) + 1),
          Fin.cast (by omega : d₃ = (d₃ - 1) + 1) c = c' :=
        ⟨⟨c.1, by omega⟩, Fin.ext rfl⟩
      rw [hc]
      refine Fin.cases ?_ (fun j ↦ ?_) c'
      · simp only [Fin.cons_zero]
      · simp only [Fin.cons_succ]
        have hj : (Fin.cast (by omega : d₂ + d₃ - 2 = (d₂ + d₃ - 2 - 1) + 1)
            (⟨d₂ - 1 + j.1, by omega⟩ : Fin (d₂ + d₃ - 2))) =
            (⟨d₂ - 2 + j.1, by omega⟩ : Fin (d₂ + d₃ - 2 - 1)).succ := Fin.ext (by simp; omega)
        rw [hj, Fin.cons_succ]
        congr 1; ext; simp; omega

/-- **Counterexample to Proposition 6(1) when `d₂ = 1`**: for `d₁ = 2, d₂ = 1, d₃ = 2, n = 2`
over `ℝ`, `(A · B) · C ≠ A · (B · C)`. -/
theorem dotProd_assoc_counterexample :
    ∃ (A : Hypermatrix 2 (Fin 2) ℝ) (B : Hypermatrix 1 (Fin 2) ℝ)
      (C : Hypermatrix 2 (Fin 2) ℝ) (γ : Fin 1 → Fin 2),
      dotProd (dotProd A B) C γ ≠ dotProd A (dotProd B C) γ := by
  let A : Hypermatrix 2 (Fin 2) ℝ := fun α ↦ if α 0 = 0 ∧ α 1 = 0 then 1 else 0
  let B : Hypermatrix 1 (Fin 2) ℝ := allOnesTensor 1 (Fin 2)
  let C : Hypermatrix 2 (Fin 2) ℝ := fun α ↦ if α 0 = 1 ∧ α 1 = 0 then 1 else 0
  let γ : Fin 1 → Fin 2 := fun _ ↦ 0
  refine ⟨A, B, C, γ, ?_⟩
  simp only [dotProd_def, dotProdAt_def, contract_apply, splitInsert_def, dotProdPair,
    Fin.sum_univ_two, A, B, C, γ]
  simp [Fin.eq_zero]

/-- **Proposition 6(2), left**: Left distributivity `(A + B) · C = A · C + B · C`. -/
theorem add_dotProd {d₁ d₂ n : ℕ} {R : Type*} [CommSemiring R]
    (A B : Hypermatrix d₁ (Fin n) R) (C : Hypermatrix d₂ (Fin n) R) :
    dotProd (A + B) C = dotProd A C + dotProd B C := by
  by_cases h : 1 ≤ d₁ ∧ 1 ≤ d₂
  · funext γ
    simp only [dotProd_apply_of_pos h.1 h.2, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  · simp [dotProd_def, h]

/-- **Proposition 6(2), right**: Right distributivity `A · (B + C) = A · B + A · C`. -/
theorem dotProd_add {d₁ d₂ n : ℕ} {R : Type*} [CommSemiring R]
    (A : Hypermatrix d₁ (Fin n) R) (B C : Hypermatrix d₂ (Fin n) R) :
    dotProd A (B + C) = dotProd A B + dotProd A C := by
  by_cases h : 1 ≤ d₁ ∧ 1 ≤ d₂
  · funext γ
    simp only [dotProd_apply_of_pos h.1 h.2, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  · simp [dotProd_def, h]

/-- **Counterexample to the typographical formula in Proposition 6(2)**: the paper writes
`A (B + C) = AB + BC`, which fails in general (`A · (B + C) ≠ A · B + B · C`). -/
theorem dotProd_right_add_paper_typo_counterexample :
    ∃ (A B C : Hypermatrix 2 (Fin 2) ℝ), dotProd A (B + C) ≠ dotProd A B + dotProd B C := by
  let A : Hypermatrix 2 (Fin 2) ℝ := allOnesTensor 2 (Fin 2)
  let B : Hypermatrix 2 (Fin 2) ℝ := 0
  let C : Hypermatrix 2 (Fin 2) ℝ := allOnesTensor 2 (Fin 2)
  refine ⟨A, B, C, fun h ↦ ?_⟩
  have h0 := congrFun h (fun _ : Fin 2 ↦ (0 : Fin 2))
  simp only [dotProd_apply_of_pos (by decide : 1 ≤ 2) (by decide : 1 ≤ 2),
    Pi.add_apply, Pi.zero_apply, A, B, C, allOnesTensor_apply, Fin.sum_univ_two] at h0
  norm_num at h0

/-- **Proposition 6(3), left**: Left scalar homogeneity `(λ A) · B = λ (A · B)`. -/
theorem smul_dotProd {d₁ d₂ n : ℕ} {R : Type*} [CommSemiring R]
    (c : R) (A : Hypermatrix d₁ (Fin n) R) (B : Hypermatrix d₂ (Fin n) R) :
    dotProd (c • A) B = c • dotProd A B := by
  by_cases h : 1 ≤ d₁ ∧ 1 ≤ d₂
  · funext γ
    simp only [dotProd_apply_of_pos h.1 h.2, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
  · simp [dotProd_def, h]

/-- **Proposition 6(3), right**: Right scalar homogeneity `A · (λ B) = λ (A · B)`. -/
theorem dotProd_smul {d₁ d₂ n : ℕ} {R : Type*} [CommSemiring R]
    (c : R) (A : Hypermatrix d₁ (Fin n) R) (B : Hypermatrix d₂ (Fin n) R) :
    dotProd A (c • B) = c • dotProd A B := by
  by_cases h : 1 ≤ d₁ ∧ 1 ≤ d₂
  · funext γ
    simp only [dotProd_apply_of_pos h.1 h.2, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _
  · simp [dotProd_def, h]

/-- The `2`-dimensional identity matrix `I` of order `n`. -/
def eyeMatrix (n : ℕ) {R : Type*} [Zero R] [One R] : Hypermatrix 2 (Fin n) R :=
  unitTensor 2 (Fin n)

/-- **Proposition 6(4), right**: Right identity law `A · I = A` for `1 ≤ d`. -/
theorem dotProd_eyeMatrix {d n : ℕ} {R : Type*} [CommSemiring R] (hd : 1 ≤ d)
    (A : Hypermatrix d (Fin n) R) (γ : Fin d → Fin n) :
    dotProd A (eyeMatrix n) (γ ∘ finCongr (by omega)) = A γ := by
  let γ' : Fin (d + 2 - 2) → Fin n := γ ∘ finCongr (by omega)
  change dotProd A (eyeMatrix n) γ' = A γ
  rw [dotProd_apply_of_pos hd (by decide : 1 ≤ 2)]
  let lastVal : Fin n := γ ⟨d - 1, by omega⟩
  rw [Finset.sum_eq_single lastVal]
  · have heye : (eyeMatrix n : Hypermatrix 2 (Fin n) R)
        (Fin.cons lastVal (fun j : Fin 1 ↦ γ' ⟨d - 1 + j.1, by omega⟩) ∘
          finCongr (by omega)) = 1 := by
      simp only [eyeMatrix, unitTensor_apply_of_pos (by decide : 0 < 2)]
      split_ifs with hall
      · rfl
      · exfalso; apply hall; intro l; fin_cases l <;> rfl
    rw [heye, mul_one]
    congr 1; funext l
    simp only [Function.comp_apply, finCongr_apply]
    obtain ⟨l', hl⟩ : ∃ l' : Fin ((d - 1) + 1), l = ⟨l'.1, by omega⟩ :=
      ⟨Fin.cast (by omega : d = (d - 1) + 1) l, Fin.ext rfl⟩
    have hcast : ∀ x : Fin ((d - 1) + 1),
        Fin.cast (by omega : d = (d - 1) + 1) ⟨x.1, by omega⟩ = x := fun _ ↦ Fin.ext rfl
    rw [hl, hcast]
    refine Fin.lastCases ?_ (fun _ ↦ ?_) l'
    · simp only [Fin.snoc_last, lastVal]; congr 1
    · simp only [Fin.snoc_castSucc, γ', Function.comp_apply, finCongr_apply]; rfl
  · intro k _ hne
    have heye : (eyeMatrix n : Hypermatrix 2 (Fin n) R)
        (Fin.cons k (fun j : Fin 1 ↦ γ' ⟨d - 1 + j.1, by omega⟩) ∘ finCongr (by omega)) = 0 := by
      simp only [eyeMatrix, unitTensor_apply_of_pos (by decide : 0 < 2)]
      split_ifs with hall
      · have h1 := hall 1
        simp only [Function.comp_apply, finCongr_apply] at h1
        exact absurd h1.symm hne
      · rfl
    rw [heye, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Proposition 6(4), left**: Left identity law `I · A = A` for `1 ≤ d`. -/
theorem eyeMatrix_dotProd {d n : ℕ} {R : Type*} [CommSemiring R] (hd : 1 ≤ d)
    (A : Hypermatrix d (Fin n) R) (γ : Fin d → Fin n) :
    dotProd (eyeMatrix n) A (γ ∘ finCongr (by omega)) = A γ := by
  let γ' : Fin (2 + d - 2) → Fin n := γ ∘ finCongr (by omega)
  change dotProd (eyeMatrix n) A γ' = A γ
  rw [dotProd_apply_of_pos (by decide : 1 ≤ 2) hd]
  let firstVal : Fin n := γ ⟨0, by omega⟩
  rw [Finset.sum_eq_single firstVal]
  · have heye : (eyeMatrix n : Hypermatrix 2 (Fin n) R)
        (Fin.snoc (fun i : Fin 1 ↦ γ' ⟨i.1, by omega⟩) firstVal ∘ finCongr (by omega)) = 1 := by
      simp only [eyeMatrix, unitTensor_apply_of_pos (by decide : 0 < 2)]
      split_ifs with hall
      · rfl
      · exfalso; apply hall; intro l; fin_cases l <;> rfl
    rw [heye, one_mul]
    congr 1; funext l
    simp only [Function.comp_apply, finCongr_apply]
    obtain ⟨l', hl⟩ : ∃ l' : Fin ((d - 1) + 1), l = ⟨l'.1, by omega⟩ :=
      ⟨Fin.cast (by omega : d = (d - 1) + 1) l, Fin.ext rfl⟩
    have hcast : ∀ x : Fin ((d - 1) + 1),
        Fin.cast (by omega : d = (d - 1) + 1) ⟨x.1, by omega⟩ = x := fun _ ↦ Fin.ext rfl
    rw [hl, hcast]
    refine Fin.cases ?_ (fun _ ↦ ?_) l'
    · simp only [Fin.cons_zero, firstVal]; congr 1
    · simp only [Fin.cons_succ, γ', Function.comp_apply, finCongr_apply]; congr 1; ext; simp; omega
  · intro k _ hne
    have heye : (eyeMatrix n : Hypermatrix 2 (Fin n) R)
        (Fin.snoc (fun i : Fin 1 ↦ γ' ⟨i.1, by omega⟩) k ∘ finCongr (by omega)) = 0 := by
      simp only [eyeMatrix, unitTensor_apply_of_pos (by decide : 0 < 2)]
      split_ifs with hall
      · have h1 := hall 1
        simp only [Function.comp_apply, finCongr_apply] at h1
        exact absurd h1 hne
      · rfl
    rw [heye, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Non-commutativity of the dot product even up to equivalence: there exist `2`-dimensional
matrices `A, B` of order `2` over `ℝ` such that `A · B ≠ B · A` and `B · A` cannot be obtained
from `A · B` by equivalent transformations. -/
theorem dotProd_not_comm_equiv :
    ∃ (A B : Hypermatrix 2 (Fin 2) ℝ),
      dotProd A B ≠ dotProd B A ∧ ¬ IsEquiv (dotProd A B) (dotProd B A) := by
  let A : Hypermatrix 2 (Fin 2) ℝ := fun α ↦ if α 0 = 0 ∧ α 1 = 0 then 1 else 0
  let B : Hypermatrix 2 (Fin 2) ℝ := fun α ↦ if α 0 = 0 ∧ α 1 = 1 then 1 else 0
  have hAB : dotProd A B ![0, 1] = 1 := by
    simp only [dotProd_apply_of_pos (by decide : 1 ≤ 2) (by decide : 1 ≤ 2),
      Fin.sum_univ_two, A, B]
    simp [Fin.snoc]
  have hBA : ∀ γ : Fin 2 → Fin 2, dotProd B A γ = 0 := by
    intro γ
    simp only [dotProd_apply_of_pos (by decide : 1 ≤ 2) (by decide : 1 ≤ 2),
      Fin.sum_univ_two, A, B]
    simp [Fin.snoc]
  refine ⟨A, B, fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := congrFun h ![0, 1]
    rw [hAB, hBA] at h1
    norm_num at h1
  · rcases h.symm with ⟨σ, τ, hEq⟩
    have h1 := congrFun hEq ![0, 1]
    simp only [hAB, permHyperplanes_apply, transpose_apply, hBA] at h1
    norm_num at h1

end DotProduct

/-! ### Section 2.6: Circle product and Proposition 7 -/

section CircleProduct

/-- Circle product `A ∘ B` of a `d₁`-dimensional matrix `A` and a `d₂`-dimensional matrix `B`
(`((d₁ - 1)(d₂ - 1) + 1)`-dimensional), matching `Hypermatrix.generalMulTensor` when
`1 ≤ d₁, 1 ≤ d₂` (`0` otherwise). -/
def circleProd {d₁ d₂ n : ℕ} {R : Type*} [CommSemiring R]
    (A : Hypermatrix d₁ (Fin n) R) (B : Hypermatrix d₂ (Fin n) R) :
    Hypermatrix ((d₁ - 1) * (d₂ - 1) + 1) (Fin n) R :=
  if h : 1 ≤ d₁ ∧ 1 ≤ d₂ then
    fun γ ↦
      Hypermatrix.generalMulTensor
        (fun α : Fin ((d₁ - 1) + 1) → Fin n ↦ A (α ∘ finCongr (by omega)))
        (fun β : Fin ((d₂ - 1) + 1) → Fin n ↦ B (β ∘ finCongr (by omega)))
        γ
  else 0

theorem circleProd_def {d₁ d₂ n : ℕ} {R : Type*} [CommSemiring R]
    (A : Hypermatrix d₁ (Fin n) R) (B : Hypermatrix d₂ (Fin n) R) :
    circleProd A B =
      if h : 1 ≤ d₁ ∧ 1 ≤ d₂ then
        fun γ ↦
          Hypermatrix.generalMulTensor
            (fun α : Fin ((d₁ - 1) + 1) → Fin n ↦ A (α ∘ finCongr (by omega)))
            (fun β : Fin ((d₂ - 1) + 1) → Fin n ↦ B (β ∘ finCongr (by omega)))
            γ
      else 0 := rfl

@[simp, grind =]
theorem circleProd_succ_succ {r k n : ℕ} {R : Type*} [CommSemiring R]
    (A : Hypermatrix (r + 1) (Fin n) R) (B : Hypermatrix (k + 1) (Fin n) R) :
    circleProd A B = Hypermatrix.generalMulTensor A B := by
  simp [circleProd_def]; rfl

theorem circleProd_apply {d₁ d₂ n : ℕ} {R : Type*} [CommSemiring R]
    (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (A : Hypermatrix d₁ (Fin n) R) (B : Hypermatrix d₂ (Fin n) R)
    (γ : Fin ((d₁ - 1) * (d₂ - 1) + 1) → Fin n) :
    circleProd A B γ =
      ∑ m : Fin (d₁ - 1) → Fin n,
        A (Fin.cons (γ 0) m ∘ finCongr (by omega)) *
        ∏ j : Fin (d₁ - 1),
          B (Fin.cons (m j) (fun l : Fin (d₂ - 1) ↦ γ (finProdFinEquiv (j, l)).succ) ∘
            finCongr (by omega)) := by
  simp [circleProd_def, hd₁, hd₂]; rfl

/-- **Proposition 7(1)**: Associativity `(A ∘ B) ∘ C = A ∘ (B ∘ C)` up to `finCongr`. -/
theorem circleProd_assoc {d₁ d₂ d₃ n : ℕ} {R : Type*} [CommSemiring R]
    (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) (hd₃ : 1 ≤ d₃)
    (A : Hypermatrix d₁ (Fin n) R) (B : Hypermatrix d₂ (Fin n) R)
    (C : Hypermatrix d₃ (Fin n) R)
    (γ : Fin ((d₁ - 1) * ((d₂ - 1) * (d₃ - 1) + 1 - 1) + 1) → Fin n) :
    circleProd (circleProd A B) C
      (γ ∘ finCongr (by simp only [Nat.add_sub_cancel, Nat.mul_assoc])) =
      circleProd A (circleProd B C) γ := by
  obtain ⟨r₁, rfl⟩ := Nat.exists_eq_add_of_le' hd₁
  obtain ⟨r₂, rfl⟩ := Nat.exists_eq_add_of_le' hd₂
  obtain ⟨r₃, rfl⟩ := Nat.exists_eq_add_of_le' hd₃
  simp only [circleProd_succ_succ]
  have h := generalMulTensor_assoc A B C γ
  rwa [circleAssocEquiv_eq_finCongr] at h

/-- **Proposition 7(2)**: Left distributivity `(A + B) ∘ C = A ∘ C + B ∘ C`. -/
theorem add_circleProd {d₁ d₂ n : ℕ} {R : Type*} [CommSemiring R]
    (A B : Hypermatrix d₁ (Fin n) R) (C : Hypermatrix d₂ (Fin n) R) :
    circleProd (A + B) C = circleProd A C + circleProd B C := by
  by_cases h : 1 ≤ d₁ ∧ 1 ≤ d₂
  · funext γ
    simp only [circleProd_apply h.1 h.2, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  · simp [circleProd_def, h]

/-- **Proposition 7(3)**: Right distributivity `A ∘ (B + C) = A ∘ B + A ∘ C` when `A` is
`2`-dimensional. -/
theorem circleProd_add_of_dim_two {d₂ n : ℕ} {R : Type*} [CommSemiring R]
    (A : Hypermatrix 2 (Fin n) R) (B C : Hypermatrix d₂ (Fin n) R) :
    circleProd A (B + C) = circleProd A B + circleProd A C := by
  by_cases h : 1 ≤ d₂
  · funext γ
    simp only [circleProd_apply (by decide : 1 ≤ 2) h, Pi.add_apply]
    dsimp only [Nat.reduceSub]
    simp only [Fin.prod_univ_one, mul_add, Finset.sum_add_distrib]
  · simp [circleProd_def, h]

/-- **Proposition 7(4)**: Left scalar homogeneity `(λ A) ∘ B = λ (A ∘ B)`. -/
theorem smul_circleProd {d₁ d₂ n : ℕ} {R : Type*} [CommSemiring R]
    (c : R) (A : Hypermatrix d₁ (Fin n) R) (B : Hypermatrix d₂ (Fin n) R) :
    circleProd (c • A) B = c • circleProd A B := by
  by_cases h : 1 ≤ d₁ ∧ 1 ≤ d₂
  · funext γ
    simp only [circleProd_apply h.1 h.2, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
  · simp [circleProd_def, h]

/-- **Proposition 7(5)**: Right scalar homogeneity `A ∘ (λ B) = λ^{d₁ - 1} (A ∘ B)`. -/
theorem circleProd_smul {d₁ d₂ n : ℕ} {R : Type*} [CommSemiring R]
    (c : R) (A : Hypermatrix d₁ (Fin n) R) (B : Hypermatrix d₂ (Fin n) R) :
    circleProd A (c • B) = (c ^ (d₁ - 1)) • circleProd A B := by
  by_cases h : 1 ≤ d₁ ∧ 1 ≤ d₂
  · funext γ
    simp only [circleProd_apply h.1 h.2, Pi.smul_apply, smul_eq_mul,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _
  · simp [circleProd_def, h]

end CircleProduct

/-! ### Section 2.7: Interrelations between operations (Proposition 8) -/

section Interrelations

/-- **Proposition 8(1)**: `(A × B) ⊗ (C × D) = (A ⊗ C) × (B ⊗ D)`. -/
theorem outerProd_kroneckerProd {d₁ d₂ n₁ n₂ : ℕ} {R : Type*} [CommSemiring R]
    (A : Hypermatrix d₁ (Fin n₁) R) (B : Hypermatrix d₂ (Fin n₁) R)
    (C : Hypermatrix d₁ (Fin n₂) R) (D : Hypermatrix d₂ (Fin n₂) R) :
    kroneckerProd (outerProd A B) (outerProd C D) =
      outerProd (kroneckerProd A C) (kroneckerProd B D) := by
  funext μ
  simp only [kroneckerProd_apply, outerProd_apply]
  exact mul_mul_mul_comm _ _ _ _

/-- **Proposition 8(2)**: `A_S × B = (A × B)_S`. -/
theorem contract_outerProd_left {d₁ d₂ n : ℕ} {R : Type*} [CommSemiring R]
    (S : Finset (Fin d₁)) (A : Hypermatrix d₁ (Fin n) R) (B : Hypermatrix d₂ (Fin n) R)
    (α : Fin (d₁ - S.card) → Fin n) (β : Fin d₂ → Fin n) :
    outerProd (contract S A) B (concatIdx α β) =
      contract (S.map ⟨Fin.castAdd d₂, Fin.castAdd_injective d₁ d₂⟩) (outerProd A B)
        (concatIdx α β ∘ finCongr (by
          have : S.card ≤ d₁ := by simpa using Finset.card_le_univ S
          rw [Finset.card_map]; omega)) := by
  have hScard : S.card ≤ d₁ := by simpa using Finset.card_le_univ S
  simp only [outerProd_apply_concatIdx, contract_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h := splitInsert_embedLeft_eq S (fun _ ↦ i) α β
  rw [← outerProd_apply_concatIdx, ← h]
  rfl

/-- **Proposition 8(3)**: `P_S(A) × B = P_S(A × B)`. -/
theorem project_outerProd_left {d₁ d₂ n : ℕ} {R : Type*} [CommSemiring R]
    (S : Finset (Fin d₁)) (A : Hypermatrix d₁ (Fin n) R) (B : Hypermatrix d₂ (Fin n) R)
    (α : Fin (d₁ - S.card) → Fin n) (β : Fin d₂ → Fin n) :
    outerProd (project S A) B (concatIdx α β) =
      project (S.map ⟨Fin.castAdd d₂, Fin.castAdd_injective d₁ d₂⟩) (outerProd A B)
        (concatIdx α β ∘ finCongr (by
          have : S.card ≤ d₁ := by simpa using Finset.card_le_univ S
          rw [Finset.card_map]; omega)) := by
  have hScard : S.card ≤ d₁ := by simpa using Finset.card_le_univ S
  let bij : S ≃ embedLeft d₂ S := Equiv.ofBijective
    (fun s : S ↦ (⟨Fin.castAdd d₂ s.1, Finset.mem_map.mpr ⟨s.1, s.2, rfl⟩⟩ : embedLeft d₂ S))
    ⟨fun _ _ h ↦ Subtype.ext (Fin.ext (by simpa using congrArg Fin.val (Subtype.mk.inj h))),
     fun p ↦ by
       rcases Finset.mem_map.mp p.2 with ⟨s, hs, hsp⟩
       exact ⟨⟨s, hs⟩, Subtype.ext hsp⟩⟩
  let e : (S → Fin n) ≃ (embedLeft d₂ S → Fin n) := Equiv.piCongrLeft' (fun _ ↦ Fin n) bij
  simp only [outerProd_apply_concatIdx, project_apply, Finset.sum_mul]
  change _ = ∑ y : embedLeft d₂ S → Fin n,
    outerProd A B (splitInsert (embedLeft d₂ S) y
      (concatIdx α β ∘ finCongr (by rw [card_embedLeft]; omega)))
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hx : e x = fun p : embedLeft d₂ S ↦
      x ⟨(Finset.mem_map.mp p.2).choose, (Finset.mem_map.mp p.2).choose_spec.1⟩ := by
    funext p
    rw [Equiv.piCongrLeft'_apply]
    congr 1; apply bij.injective; rw [Equiv.apply_symm_apply]
    exact Subtype.ext (Finset.mem_map.mp p.2).choose_spec.2.symm
  have h := splitInsert_embedLeft_eq S x α β
  rw [← outerProd_apply_concatIdx, ← h, ← hx]

/-- **Proposition 8(4) (corrected)**: `(A ·_{i,j} B) × C = A ·_{i,j} (B × C)`. -/
theorem dotProdAt_outerProd_right {d₁ d₂ d₃ n : ℕ} {R : Type*} [CommSemiring R]
    (i : Fin d₁) (j : Fin d₂)
    (A : Hypermatrix d₁ (Fin n) R) (B : Hypermatrix d₂ (Fin n) R) (C : Hypermatrix d₃ (Fin n) R)
    (α : Fin (d₁ - 1) → Fin n) (β : Fin (d₂ - 1) → Fin n) (γ : Fin d₃ → Fin n) :
    outerProd (dotProdAt i j A B) C (concatIdx (concatIdx α β ∘ finCongr (by
      have := i.2; have := j.2; omega)) γ) =
      dotProdAt i (Fin.castAdd d₃ j) A (outerProd B C)
        (concatIdx α (concatIdx β γ ∘ finCongr (by have := j.2; omega) :
          Fin ((d₂ + d₃) - 1) → Fin n) ∘ finCongr (by
            have := i.2; have := j.2; omega)) := by
  have hd₂ : 1 ≤ d₂ := by have := j.2; omega
  rw [outerProd_apply_concatIdx, dotProdAt_apply, dotProdAt_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_assoc]
  congr 1
  have hins : insertCoord (Fin.castAdd d₃ j) k (concatIdx β γ ∘ finCongr (by omega)) =
      concatIdx (insertCoord j k β) γ := by
    have h1 := splitInsert_embedLeft_eq ({j} : Finset (Fin d₂)) (fun _ ↦ k) β γ
    have hmap : embedLeft d₃ ({j} : Finset (Fin d₂)) = {Fin.castAdd d₃ j} := by
      ext x
      simp only [mem_embedLeft, Finset.mem_singleton, exists_eq_left]
      exact eq_comm
    funext l
    by_cases hl : l = Fin.castAdd d₃ j
    · subst hl; rw [insertCoord_apply_self, concatIdx_apply_castAdd, insertCoord_apply_self]
    · have hlS : l ∉ ({Fin.castAdd d₃ j} : Finset (Fin (d₂ + d₃))) := by simpa using hl
      have hlE : l ∉ embedLeft d₃ ({j} : Finset (Fin d₂)) := by rw [hmap]; exact hlS
      have h1l := congrFun h1 l
      rw [splitInsert_apply_of_notMem (embedLeft d₃ {j}) _ _ hlE] at h1l
      dsimp [insertCoord]
      rw [splitInsert_apply_of_notMem {Fin.castAdd d₃ j} _ _ hlS]
      refine Eq.trans (congrArg (concatIdx β γ) (Fin.ext ?_)) h1l
      simp only [finCongr_apply]
      exact complOrderIso_symm_val_eq hmap.symm l hlS hlE
  rw [hins, outerProd_apply_concatIdx]

/-- **Counterexample to Proposition 8(4) as stated in the paper**: the paper writes
`(A ·_{i,j} B) × C = (A × C) ·_{i,j} (B × C)`, which fails even for `d₃ = 0` (where both sides
have identical dimension `2`), because the right-hand side is quadratic in `C` while the
left-hand side is linear in `C`. -/
theorem prop8_item4_counterexample :
    ∃ (A B : Hypermatrix 2 (Fin 2) ℝ) (C : Hypermatrix 0 (Fin 2) ℝ),
      outerProd (dotProdAt (0 : Fin 2) (0 : Fin 2) A B) C ≠
        dotProdAt (0 : Fin 2) (0 : Fin 2) (outerProd A C) (outerProd B C) := by
  let A : Hypermatrix 2 (Fin 2) ℝ := unitTensor 2 (Fin 2)
  let B : Hypermatrix 2 (Fin 2) ℝ := unitTensor 2 (Fin 2)
  let C : Hypermatrix 0 (Fin 2) ℝ := (2 : ℝ) • allOnesTensor 0 (Fin 2)
  refine ⟨A, B, C, fun h ↦ ?_⟩
  have h0 := congrFun h (fun _ : Fin 2 ↦ (0 : Fin 2))
  simp only [outerProd_apply, dotProdAt_def, contract_apply, splitInsert_def, dotProdPair,
    Fin.sum_univ_two, A, B, C, unitTensor_apply_of_pos (by decide : 0 < 2),
    allOnesTensor_apply, Pi.smul_apply, smul_eq_mul] at h0
  simp at h0

/-- Dimension mismatch in Proposition 8(4) as stated in the paper: whenever `d₁, d₂, d₃ ≥ 1`,
`(A ·_{i,j} B) × C` has dimension `(d₁ + d₂ - 2) + d₃`, whereas `(A × C) ·_{i,j} (B × C)` has
dimension `(d₁ + d₃) + (d₂ + d₃) - 2`, which differs by `d₃ > 0`. -/
theorem prop8_item4_dim_mismatch {d₁ d₂ d₃ : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) (hd₃ : 1 ≤ d₃) :
    (d₁ + d₂ - 2) + d₃ ≠ (d₁ + d₃) + (d₂ + d₃) - 2 := by
  omega

/-- **Proposition 8(5)**: `A_S ⊗ B_S = (A ⊗ B)_S`. -/
theorem contract_kroneckerProd {d n₁ n₂ : ℕ} {R : Type*} [CommSemiring R]
    (S : Finset (Fin d)) (A : Hypermatrix d (Fin n₁) R) (B : Hypermatrix d (Fin n₂) R) :
    kroneckerProd (contract S A) (contract S B) = contract S (kroneckerProd A B) := by
  funext γ
  simp only [kroneckerProd_apply, contract_apply, Finset.sum_mul_sum]
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp finProdFinEquiv]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  congr 1 <;> (congr 1; funext k; by_cases hk : k ∈ S <;> simp [hk])

/-- **Proposition 8(6)**: `P_S(A ⊗ B) = P_S(A) ⊗ P_S(B)`. -/
theorem project_kroneckerProd {d n₁ n₂ : ℕ} {R : Type*} [CommSemiring R]
    (S : Finset (Fin d)) (A : Hypermatrix d (Fin n₁) R) (B : Hypermatrix d (Fin n₂) R) :
    project S (kroneckerProd A B) = kroneckerProd (project S A) (project S B) := by
  let e : (S → Fin n₁) × (S → Fin n₂) ≃ (S → Fin (n₁ * n₂)) :=
    (Equiv.arrowProdEquivProdArrow S (fun _ ↦ Fin n₁) (fun _ ↦ Fin n₂)).symm.trans
      (Equiv.piCongrRight fun _ ↦ finProdFinEquiv)
  funext γ
  simp only [project_apply, kroneckerProd_apply, Finset.sum_mul_sum]
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  congr 1 <;> (congr 1; funext k; by_cases hk : k ∈ S <;> simp [e, hk])

/-- **Proposition 8(7)**: `(A ⊗ B) · (C ⊗ D) = (A · C) ⊗ (B · D)`. -/
theorem kroneckerProd_dotProd {d₁ d₂ n₁ n₂ : ℕ} {R : Type*} [CommSemiring R]
    (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (A : Hypermatrix d₁ (Fin n₁) R) (B : Hypermatrix d₁ (Fin n₂) R)
    (C : Hypermatrix d₂ (Fin n₁) R) (D : Hypermatrix d₂ (Fin n₂) R) :
    dotProd (kroneckerProd A B) (kroneckerProd C D) =
      kroneckerProd (dotProd A C) (dotProd B D) := by
  funext γ
  simp only [dotProd_apply_of_pos hd₁ hd₂, kroneckerProd_apply, Finset.sum_mul_sum]
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp finProdFinEquiv]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [mul_mul_mul_comm]
  refine congr (congr_arg (HMul.hMul : R → R → R) ?_) ?_
  · congr 1
    · congr 1; funext l
      simp only [Function.comp_apply, finCongr_apply]
      have hl : Fin.cast (by omega) l = (⟨l.1, by omega⟩ : Fin ((d₁ - 1) + 1)) := Fin.ext rfl
      rw [hl]
      refine Fin.lastCases ?_ (fun _ ↦ ?_) (⟨l.1, by omega⟩ : Fin ((d₁ - 1) + 1)) <;> simp
    · congr 1; funext l
      simp only [Function.comp_apply, finCongr_apply]
      have hl : Fin.cast (by omega) l = (⟨l.1, by omega⟩ : Fin ((d₂ - 1) + 1)) := Fin.ext rfl
      rw [hl]
      refine Fin.cases ?_ (fun _ ↦ ?_) (⟨l.1, by omega⟩ : Fin ((d₂ - 1) + 1)) <;> simp
  · congr 1
    · congr 1; funext l
      simp only [Function.comp_apply, finCongr_apply]
      have hl : Fin.cast (by omega) l = (⟨l.1, by omega⟩ : Fin ((d₁ - 1) + 1)) := Fin.ext rfl
      rw [hl]
      refine Fin.lastCases ?_ (fun _ ↦ ?_) (⟨l.1, by omega⟩ : Fin ((d₁ - 1) + 1)) <;> simp
    · congr 1; funext l
      simp only [Function.comp_apply, finCongr_apply]
      have hl : Fin.cast (by omega) l = (⟨l.1, by omega⟩ : Fin ((d₂ - 1) + 1)) := Fin.ext rfl
      rw [hl]
      refine Fin.cases ?_ (fun _ ↦ ?_) (⟨l.1, by omega⟩ : Fin ((d₂ - 1) + 1)) <;> simp

/-- **Proposition 8(8)**: If `S ∩ T = ∅`, then `P_T(A_S) = (P_T(A))_S`. -/
theorem project_contract_comm {d n : ℕ} {R : Type*} [AddCommMonoid R]
    {S T : Finset (Fin d)} (hST : Disjoint S T) (A : Hypermatrix d (Fin n) R)
    (γ : Fin (d - T.card - (transportFinset T S).card) → Fin n) :
    project (transportFinset S T) (contract S A) (γ ∘ finCongr (by
      rw [card_transportFinset_of_disjoint hST,
        card_transportFinset_of_disjoint hST.symm]; omega)) =
      contract (transportFinset T S) (project T A) γ := by
  simp only [project_apply, contract_apply]
  rw [← Equiv.sum_comp (transportFunEquiv hST).symm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  have h := congrArg A (splitInsert_disjoint_eq hST (fun _ ↦ i) y γ (by
    rw [card_transportFinset_of_disjoint hST, card_transportFinset_of_disjoint hST.symm]; omega))
  rwa [transportFunEquiv_symm_const hST.symm i] at h

/-- **Proposition 8(9)**: If `d₁ ∉ S`, then `A_S · B = (A · B)_S`. -/
theorem contract_dotProd_left {d₁ d₂ n : ℕ} {R : Type*} [CommSemiring R]
    (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (S : Finset (Fin d₁)) (hlast : ⟨d₁ - 1, by omega⟩ ∉ S)
    (A : Hypermatrix d₁ (Fin n) R) (B : Hypermatrix d₂ (Fin n) R)
    (γ : Fin (d₁ + d₂ - 2 - (embedLeftDot d₂ hd₁ hd₂ S hlast).card) → Fin n) :
    have hScard : S.card ≤ d₁ - 1 := card_le_sub_one_of_notMem_last hd₁ S hlast
    dotProd (contract S A) B (γ ∘ finCongr (by rw [card_embedLeftDot]; omega)) =
      contract (embedLeftDot d₂ hd₁ hd₂ S hlast) (dotProd A B) γ := by
  intro hScard
  have hdim : (d₁ - S.card) + d₂ - 2 =
      d₁ + d₂ - 2 - (embedLeftDot d₂ hd₁ hd₂ S hlast).card := by
    rw [card_embedLeftDot]; omega
  rw [dotProd_apply_of_pos (by omega) hd₂, contract_apply]
  simp_rw [contract_apply, dotProd_apply_of_pos hd₁ hd₂, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  obtain ⟨h1, h2⟩ := splitInsert_embedLeftDot_eq hd₁ hd₂ S hlast hScard hdim (fun _ ↦ i) k γ
  simp_rw [h2]
  rw [h1]

/-- **Proposition 8(10)**: If `d₁ ∉ S`, then `P_S(A) · B = P_S(A · B)`. -/
theorem project_dotProd_left {d₁ d₂ n : ℕ} {R : Type*} [CommSemiring R]
    (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (S : Finset (Fin d₁)) (hlast : ⟨d₁ - 1, by omega⟩ ∉ S)
    (A : Hypermatrix d₁ (Fin n) R) (B : Hypermatrix d₂ (Fin n) R)
    (γ : Fin (d₁ + d₂ - 2 - (embedLeftDot d₂ hd₁ hd₂ S hlast).card) → Fin n) :
    have hScard : S.card ≤ d₁ - 1 := card_le_sub_one_of_notMem_last hd₁ S hlast
    dotProd (project S A) B (γ ∘ finCongr (by rw [card_embedLeftDot]; omega)) =
      project (embedLeftDot d₂ hd₁ hd₂ S hlast) (dotProd A B) γ := by
  intro hScard
  have hdim : (d₁ - S.card) + d₂ - 2 =
      d₁ + d₂ - 2 - (embedLeftDot d₂ hd₁ hd₂ S hlast).card := by
    rw [card_embedLeftDot]; omega
  let E := embedLeftDot d₂ hd₁ hd₂ S hlast
  let fEmbed : S → E := fun s ↦ ⟨⟨s.1.1, by
    have hne : s.1 ≠ ⟨d₁ - 1, by omega⟩ := fun h ↦ hlast (h ▸ s.2)
    have hlt : s.1.1 < d₁ - 1 := Nat.lt_of_le_of_ne (by omega) (Fin.val_ne_of_ne hne)
    omega⟩, Finset.mem_map.mpr ⟨⟨s.1, s.2⟩, Finset.mem_univ _, rfl⟩⟩
  let bij : S ≃ E := Equiv.ofBijective fEmbed
    ⟨fun _ _ h ↦ Subtype.ext (Fin.ext (Fin.mk.inj (Subtype.mk.inj h))),
     fun p ↦ by rcases Finset.mem_map.mp p.2 with ⟨s, -, hsp⟩; exact ⟨⟨s.1, s.2⟩, Subtype.ext hsp⟩⟩
  let e : (S → Fin n) ≃ (E → Fin n) := Equiv.piCongrLeft' (fun _ ↦ Fin n) bij
  rw [dotProd_apply_of_pos (by omega) hd₂, project_apply]
  simp_rw [project_apply, dotProd_apply_of_pos hd₁ hd₂, Finset.sum_mul]
  rw [← Equiv.sum_comp e, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  obtain ⟨h1, h2⟩ := splitInsert_embedLeftDot_eq hd₁ hd₂ S hlast hScard hdim x k γ
  have hx : e x = fun p : E ↦ x (Finset.mem_map.mp p.2).choose := by
    funext p
    rw [Equiv.piCongrLeft'_apply]
    congr 1
    apply bij.injective
    rw [Equiv.apply_symm_apply]
    exact Subtype.ext (Fin.ext (Fin.mk.inj (Finset.mem_map.mp p.2).choose_spec.2.symm))
  simp_rw [h2]
  rw [h1, ← hx]

end Interrelations

end Papers.arxiv_2303_17278
