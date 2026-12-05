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

public import Papers.arxiv_2303_17278.OperationsAux

/-!
# Auxiliary Index-Splitting Lemmas for Products of Multidimensional Matrices

Supporting index equivalences and coordinate-splitting identities for the circle product and
interrelations between multidimensional matrix operations in Section 2 of A. A. Taranenko,
*Products of multidimensional matrices, stochastic matrices, and permanents*
(`arXiv:2303.17278`).
-/

@[expose] public section

namespace Papers.arxiv_2303_17278

open scoped BigOperators

section CircleProductAux

/-- Canonical multi-index equivalence `Fin ((r₁ * r₂) * r₃ + 1) ≃ Fin (r₁ * (r₂ * r₃) + 1)`
for associativity of the circle product. -/
def circleAssocEquiv (r₁ r₂ r₃ : ℕ) :
    Fin ((r₁ * r₂) * r₃ + 1) ≃ Fin (r₁ * (r₂ * r₃) + 1) :=
  let e : Fin ((r₁ * r₂) * r₃) ≃ Fin (r₁ * (r₂ * r₃)) :=
    finProdFinEquiv.symm.trans
      ((Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl (Fin r₃))).trans
        ((Equiv.prodAssoc (Fin r₁) (Fin r₂) (Fin r₃)).trans
          ((Equiv.prodCongr (Equiv.refl (Fin r₁)) finProdFinEquiv).trans finProdFinEquiv)))
  { toFun := Fin.cases 0 (fun j ↦ (e j).succ)
    invFun := Fin.cases 0 (fun j ↦ (e.symm j).succ)
    left_inv := Fin.cases (by simp) (fun j ↦ by simp)
    right_inv := Fin.cases (by simp) (fun j ↦ by simp) }

@[simp, grind =]
theorem circleAssocEquiv_zero (r₁ r₂ r₃ : ℕ) :
    circleAssocEquiv r₁ r₂ r₃ 0 = 0 := by
  simp [circleAssocEquiv]

@[simp, grind =]
theorem circleAssocEquiv_succ_prod (r₁ r₂ r₃ : ℕ) (j₁ : Fin r₁) (j₂ : Fin r₂) (j₃ : Fin r₃) :
    circleAssocEquiv r₁ r₂ r₃
      (finProdFinEquiv (finProdFinEquiv (j₁, j₂), j₃)).succ =
      (finProdFinEquiv (j₁, finProdFinEquiv (j₂, j₃))).succ := by
  dsimp [circleAssocEquiv]
  simp only [Equiv.coe_fn_mk, Fin.cases_succ, Equiv.prodCongr_apply,
    Prod.map_apply, Equiv.symm_apply_apply, Equiv.refl_apply, Equiv.prodAssoc_apply]

theorem circleAssocEquiv_eq_finCongr (r₁ r₂ r₃ : ℕ) :
    circleAssocEquiv r₁ r₂ r₃ = finCongr (by rw [Nat.mul_assoc]) := by
  refine Equiv.ext fun x ↦ Fin.cases (by simp) (fun q ↦ ?_) x
  obtain ⟨⟨p, j₃⟩, rfl⟩ := finProdFinEquiv.surjective q
  obtain ⟨⟨j₁, j₂⟩, rfl⟩ := finProdFinEquiv.surjective p
  rw [circleAssocEquiv_succ_prod]
  apply Fin.ext
  simp [finProdFinEquiv]
  ring

theorem generalMulTensor_assoc {r₁ r₂ r₃ n : ℕ} {R : Type*} [CommSemiring R]
    (A : Hypermatrix (r₁ + 1) (Fin n) R) (B : Hypermatrix (r₂ + 1) (Fin n) R)
    (C : Hypermatrix (r₃ + 1) (Fin n) R)
    (γ : Fin (r₁ * (r₂ * r₃) + 1) → Fin n) :
    Hypermatrix.generalMulTensor (Hypermatrix.generalMulTensor A B) C
      (γ ∘ circleAssocEquiv r₁ r₂ r₃) =
      Hypermatrix.generalMulTensor A (Hypermatrix.generalMulTensor B C) γ := by
  let e : (Fin r₁ → (Fin r₂ → Fin n)) ≃ (Fin (r₁ * r₂) → Fin n) :=
    (Equiv.curry (Fin r₁) (Fin r₂) (Fin n)).symm.trans
      (Equiv.piCongrLeft' (fun _ ↦ Fin n) finProdFinEquiv)
  have hep (p : Fin r₁ → (Fin r₂ → Fin n)) (j₁ : Fin r₁) (j₂ : Fin r₂) :
      e p (finProdFinEquiv (j₁, j₂)) = p j₁ j₂ := by simp [e]
  calc
    Hypermatrix.generalMulTensor (Hypermatrix.generalMulTensor A B) C
        (γ ∘ circleAssocEquiv r₁ r₂ r₃)
      = ∑ m : Fin (r₁ * r₂) → Fin n,
          Hypermatrix.generalMulTensor A B (Fin.cons (γ 0) m) *
            ∏ j : Fin (r₁ * r₂),
              C (Fin.cons (m j) (fun j₃ ↦
                γ (circleAssocEquiv r₁ r₂ r₃ (finProdFinEquiv (j, j₃)).succ))) := by
        simp [Hypermatrix.generalMulTensor_apply, Hypermatrix.generalMul_def]
    _ = ∑ p : Fin r₁ → (Fin r₂ → Fin n),
          Hypermatrix.generalMulTensor A B (Fin.cons (γ 0) (e p)) *
            ∏ j : Fin (r₁ * r₂),
              C (Fin.cons (e p j) (fun j₃ ↦
                γ (circleAssocEquiv r₁ r₂ r₃ (finProdFinEquiv (j, j₃)).succ))) :=
        (Equiv.sum_comp e _).symm
    _ = ∑ p : Fin r₁ → (Fin r₂ → Fin n),
          ∑ m₁ : Fin r₁ → Fin n,
            A (Fin.cons (γ 0) m₁) *
              ((∏ j₁ : Fin r₁, B (Fin.cons (m₁ j₁) (p j₁))) *
                ∏ j : Fin (r₁ * r₂),
                  C (Fin.cons (e p j) (fun j₃ ↦
                    γ (circleAssocEquiv r₁ r₂ r₃ (finProdFinEquiv (j, j₃)).succ)))) := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Hypermatrix.generalMulTensor_cons, Hypermatrix.generalMul_def, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
        simp_rw [hep]
        rw [mul_assoc]
    _ = ∑ m₁ : Fin r₁ → Fin n,
          A (Fin.cons (γ 0) m₁) *
            ∑ p : Fin r₁ → (Fin r₂ → Fin n),
              (∏ j₁ : Fin r₁, B (Fin.cons (m₁ j₁) (p j₁))) *
                ∏ j : Fin (r₁ * r₂),
                  C (Fin.cons (e p j) (fun j₃ ↦
                    γ (circleAssocEquiv r₁ r₂ r₃ (finProdFinEquiv (j, j₃)).succ))) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
        rw [Finset.mul_sum]
    _ = Hypermatrix.generalMulTensor A (Hypermatrix.generalMulTensor B C) γ := by
        simp only [Hypermatrix.generalMulTensor_apply, Hypermatrix.generalMul_def]
        refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
        congr 1
        have hrew : ∀ p : Fin r₁ → (Fin r₂ → Fin n),
            (∏ j₁ : Fin r₁, B (Fin.cons (m₁ j₁) (p j₁))) *
              (∏ j : Fin (r₁ * r₂),
                C (Fin.cons (e p j) (fun j₃ ↦
                  γ (circleAssocEquiv r₁ r₂ r₃ (finProdFinEquiv (j, j₃)).succ)))) =
            ∏ j₁ : Fin r₁,
              (B (Fin.cons (m₁ j₁) (p j₁)) *
                ∏ j₂ : Fin r₂,
                  C (Fin.cons (p j₁ j₂) (fun j₃ ↦
                    Fin.cons (α := fun _ ↦ Fin n) (m₁ j₁)
                      (fun l ↦ γ (finProdFinEquiv (j₁, l)).succ)
                      (finProdFinEquiv (j₂, j₃)).succ))) := by
          intro p
          rw [← Equiv.prod_comp finProdFinEquiv, Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun j₁ _ ↦ ?_
          congr 1
          refine Finset.prod_congr rfl fun j₂ _ ↦ ?_
          simp_rw [hep, circleAssocEquiv_succ_prod]
          rfl
        simp_rw [hrew]
        exact (Fintype.prod_sum (fun j₁ (v : Fin r₂ → Fin n) ↦
          B (Fin.cons (m₁ j₁) v) *
            ∏ j₂ : Fin r₂,
              C (Fin.cons (v j₂) (fun j₃ : Fin r₃ ↦
                Fin.cons (α := fun _ ↦ Fin n) (m₁ j₁)
                  (fun l ↦ γ (finProdFinEquiv (j₁, l)).succ)
                  (finProdFinEquiv (j₂, j₃)).succ)))).symm

end CircleProductAux

section InterrelationsAux

/-- Embed `S : Finset (Fin d₁)` into the left block of `Fin (d₁ + d₂)`. -/
def embedLeft {d₁ : ℕ} (d₂ : ℕ) (S : Finset (Fin d₁)) : Finset (Fin (d₁ + d₂)) :=
  S.map ⟨Fin.castAdd d₂, Fin.castAdd_injective d₁ d₂⟩

@[simp, grind =]
theorem card_embedLeft {d₁ : ℕ} (d₂ : ℕ) (S : Finset (Fin d₁)) :
    (embedLeft d₂ S).card = S.card :=
  Finset.card_map _

@[simp, grind =]
theorem mem_embedLeft {d₁ : ℕ} (d₂ : ℕ) (S : Finset (Fin d₁)) (k : Fin (d₁ + d₂)) :
    k ∈ embedLeft d₂ S ↔ ∃ s ∈ S, Fin.castAdd d₂ s = k :=
  Finset.mem_map

theorem splitInsert_embedLeft_eq {d₁ d₂ n : ℕ} (S : Finset (Fin d₁))
    (x : S → Fin n) (α : Fin (d₁ - S.card) → Fin n) (β : Fin d₂ → Fin n) :
    splitInsert (embedLeft d₂ S)
      (fun p ↦ x ⟨(Finset.mem_map.mp p.2).choose, (Finset.mem_map.mp p.2).choose_spec.1⟩)
      (concatIdx α β ∘ finCongr (by
        have : S.card ≤ d₁ := by simpa using Finset.card_le_univ S
        rw [card_embedLeft]; omega)) =
    concatIdx (splitInsert S x α) β := by
  have hScard : S.card ≤ d₁ := by simpa using Finset.card_le_univ S
  let f : Fin ((d₁ - S.card) + d₂) → Fin (d₁ + d₂) :=
    Fin.addCases
      (fun a ↦ Fin.castAdd d₂ (complOrderIso S a).1)
      (fun b ↦ Fin.natAdd d₁ b)
  have hf_mono : StrictMono f := by
    intro a b hab
    revert hab
    refine Fin.addCases (fun a₁ ↦ Fin.addCases (fun b₁ ↦ ?_) (fun _ ↦ ?_) b)
      (fun a₂ ↦ Fin.addCases (fun b₁ ↦ ?_) (fun b₂ ↦ ?_) b) a
    · intro hab
      simp only [f, Fin.addCases_left, Fin.lt_def, Fin.val_castAdd] at hab ⊢
      exact (complOrderIso S).lt_iff_lt.mpr hab
    · intro _
      simp only [f, Fin.addCases_left, Fin.addCases_right, Fin.lt_def, Fin.val_castAdd,
        Fin.val_natAdd]; omega
    · intro hab
      simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd] at hab
      have := b₁.2; omega
    · intro hab
      simp only [f, Fin.addCases_right, Fin.lt_def, Fin.val_natAdd] at hab ⊢; omega
  have hf_mem : ∀ r, f r ∈ complFinset (embedLeft d₂ S) := by
    intro r
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) r
    · simp only [f, Fin.addCases_left, mem_complFinset_iff, embedLeft, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      rintro ⟨s, hs, h⟩
      have h2 := mem_complFinset_iff.mp (complOrderIso S a).2
      have hs' : s = (complOrderIso S a).1 := Fin.ext (by simpa using congrArg Fin.val h)
      rw [hs'] at hs; exact h2 hs
    · simp only [f, Fin.addCases_right, mem_complFinset_iff, embedLeft, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      rintro ⟨_, -, h⟩
      have hval := congrArg Fin.val h; simp at hval; omega
  funext k
  refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) k
  · rw [concatIdx_apply_castAdd]
    by_cases haS : a ∈ S
    · have haE : Fin.castAdd d₂ a ∈ embedLeft d₂ S := Finset.mem_map.mpr ⟨a, haS, rfl⟩
      rw [splitInsert_apply_of_mem (embedLeft d₂ S) _ _ haE, splitInsert_apply_of_mem S _ _ haS]
      congr 1; apply Subtype.ext
      exact Fin.ext (by simpa using congrArg Fin.val (Finset.mem_map.mp haE).choose_spec.2)
    · have ha : a ∈ complFinset S := mem_complFinset_iff.mpr haS
      let m := (complOrderIso S).symm ⟨a, ha⟩
      have ha_eq : a = (complOrderIso S m).1 := (complOrderIso_symm_val S haS).symm
      rw [ha_eq, splitInsert_apply_complOrderIso]
      have h1 := splitInsert_apply_of_orderIso (embedLeft d₂ S)
        (by rw [card_embedLeft]; omega) f hf_mono hf_mem
        (fun p ↦ x ⟨(Finset.mem_map.mp p.2).choose, (Finset.mem_map.mp p.2).choose_spec.1⟩)
        (concatIdx α β ∘ finCongr (by rw [card_embedLeft]; omega)) (Fin.castAdd d₂ m)
      simpa [f, finCongr_apply] using h1
  · rw [concatIdx_apply_natAdd]
    have h1 := splitInsert_apply_of_orderIso (embedLeft d₂ S)
      (by rw [card_embedLeft]; omega) f hf_mono hf_mem
      (fun p ↦ x ⟨(Finset.mem_map.mp p.2).choose, (Finset.mem_map.mp p.2).choose_spec.1⟩)
      (concatIdx α β ∘ finCongr (by rw [card_embedLeft]; omega)) (Fin.natAdd (d₁ - S.card) b)
    simpa [f, finCongr_apply] using h1

theorem complOrderIso_symm_val_eq {d : ℕ} {S₁ S₂ : Finset (Fin d)} (hS : S₁ = S₂)
    (l : Fin d) (hl₁ : l ∉ S₁) (hl₂ : l ∉ S₂) :
    ((complOrderIso S₁).symm ⟨l, mem_complFinset_iff.mpr hl₁⟩).1 =
      ((complOrderIso S₂).symm ⟨l, mem_complFinset_iff.mpr hl₂⟩).1 := by
  subst hS; rfl

/-- Cardinality bound `S.card ≤ d₁ - 1` when `⟨d₁ - 1, _⟩ ∉ S`. -/
theorem card_le_sub_one_of_notMem_last {d₁ : ℕ} (hd₁ : 1 ≤ d₁)
    (S : Finset (Fin d₁)) (hlast : ⟨d₁ - 1, by omega⟩ ∉ S) :
    S.card ≤ d₁ - 1 := by
  have hsub : S ⊆ Finset.univ.erase ⟨d₁ - 1, by omega⟩ := fun s hs ↦
    Finset.mem_erase.mpr ⟨fun h ↦ hlast (h ▸ hs), Finset.mem_univ s⟩
  have hc := Finset.card_le_card hsub
  rwa [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hc

/-- Embed `S : Finset (Fin d₁)` (with `⟨d₁ - 1, _⟩ ∉ S`) into `Fin (d₁ + d₂ - 2)`. -/
def embedLeftDot {d₁ : ℕ} (d₂ : ℕ) (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (S : Finset (Fin d₁)) (hlast : ⟨d₁ - 1, by omega⟩ ∉ S) :
    Finset (Fin (d₁ + d₂ - 2)) :=
  S.attach.map ⟨fun s ↦ ⟨s.1.1, by
    have hne : s.1 ≠ ⟨d₁ - 1, by omega⟩ := fun h ↦ hlast (h ▸ s.2)
    have hlt : s.1.1 < d₁ - 1 := Nat.lt_of_le_of_ne (by omega) (Fin.val_ne_of_ne hne)
    omega⟩, fun _ _ h ↦ Subtype.ext (Fin.ext (Fin.mk.inj h))⟩

@[simp, grind =]
theorem card_embedLeftDot {d₁ : ℕ} (d₂ : ℕ) (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (S : Finset (Fin d₁)) (hlast : ⟨d₁ - 1, by omega⟩ ∉ S) :
    (embedLeftDot d₂ hd₁ hd₂ S hlast).card = S.card := by
  rw [embedLeftDot, Finset.card_map, Finset.card_attach]

theorem splitInsert_embedLeftDot_eq {d₁ d₂ n : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (S : Finset (Fin d₁)) (hlast : ⟨d₁ - 1, by omega⟩ ∉ S)
    (hScard : S.card ≤ d₁ - 1)
    (hdim : (d₁ - S.card) + d₂ - 2 =
      d₁ + d₂ - 2 - (embedLeftDot d₂ hd₁ hd₂ S hlast).card)
    (x : S → Fin n) (k : Fin n)
    (γ : Fin (d₁ + d₂ - 2 - (embedLeftDot d₂ hd₁ hd₂ S hlast).card) → Fin n) :
    splitInsert S x (Fin.snoc
        (fun i : Fin (d₁ - S.card - 1) ↦ (γ ∘ finCongr hdim) ⟨i.1, by omega⟩) k ∘
          finCongr (by omega)) =
      Fin.snoc (fun r : Fin (d₁ - 1) ↦ splitInsert (embedLeftDot d₂ hd₁ hd₂ S hlast)
        (fun p ↦ x (Finset.mem_map.mp p.2).choose) γ
        ⟨r.1, by omega⟩) k ∘ finCongr (by omega) ∧
    ∀ j : Fin (d₂ - 1),
      (γ ∘ finCongr hdim) ⟨(d₁ - S.card - 1) + j.1, by omega⟩ =
      splitInsert (embedLeftDot d₂ hd₁ hd₂ S hlast)
        (fun p ↦ x (Finset.mem_map.mp p.2).choose) γ
        ⟨(d₁ - 1) + j.1, by omega⟩ := by
  have hEcard : (embedLeftDot d₂ hd₁ hd₂ S hlast).card = S.card :=
    card_embedLeftDot d₂ hd₁ hd₂ S hlast
  let x' : embedLeftDot d₂ hd₁ hd₂ S hlast → Fin n := fun p ↦
    x (Finset.mem_map.mp p.2).choose
  let S' : Finset (Fin (d₁ - 1)) :=
    S.attach.map ⟨fun s ↦ ⟨s.1.1, by
      have hne : s.1 ≠ ⟨d₁ - 1, by omega⟩ := fun h ↦ hlast (h ▸ s.2)
      exact Nat.lt_of_le_of_ne (by omega) (Fin.val_ne_of_ne hne)⟩,
      fun _ _ h ↦ Subtype.ext (Fin.ext (Fin.mk.inj h))⟩
  have hS'card : S'.card = S.card := by simp [S']
  let f₁ : Fin (d₁ - S.card) → Fin d₁ := fun r ↦
    Fin.lastCases ⟨d₁ - 1, by omega⟩
      (fun a : Fin (d₁ - S.card - 1) ↦
        ⟨(complOrderIso S' (finCongr (by rw [hS'card]; omega) a)).1.1, by omega⟩)
      (finCongr (by omega) r)
  have hf₁_mono : StrictMono f₁ := by
    intro a b hab
    let a' : Fin ((d₁ - S.card - 1) + 1) := finCongr (by omega) a
    let b' : Fin ((d₁ - S.card - 1) + 1) := finCongr (by omega) b
    have hab' : a' < b' := hab
    dsimp [f₁]
    change Fin.lastCases (motive := fun _ ↦ Fin d₁) _ _ a' <
      Fin.lastCases (motive := fun _ ↦ Fin d₁) _ _ b'
    revert hab'
    refine Fin.lastCases ?_ (fun a₁ ↦ ?_) a'
    · intro hab'
      exact absurd hab' (not_lt_of_ge (Fin.le_last _))
    · refine Fin.lastCases ?_ (fun b₁ ↦ ?_) b'
      · intro _
        simp only [Fin.lastCases_castSucc, Fin.lastCases_last, Fin.lt_def]
        exact ((complOrderIso S' (finCongr (by rw [hS'card]; omega) a₁)).1).2
      · intro hab'
        have hlt : a₁ < b₁ := Fin.castSucc_lt_castSucc_iff.mp hab'
        simp only [Fin.lastCases_castSucc, Fin.lt_def]
        exact (complOrderIso S').lt_iff_lt.mpr hlt
  have hf₁_mem : ∀ r, f₁ r ∈ complFinset S := by
    intro r
    dsimp [f₁]
    refine Fin.lastCases (by simp [hlast]) (fun a ↦ ?_) (finCongr (by omega) r)
    simp only [Fin.lastCases_castSucc, mem_complFinset_iff]
    intro hmem
    have hmem' : (complOrderIso S' (finCongr (by rw [hS'card]; omega) a)).1 ∈ S' :=
      Finset.mem_map.mpr ⟨⟨⟨(complOrderIso S' _).1.1, by omega⟩, hmem⟩, Finset.mem_univ _,
        Fin.ext rfl⟩
    exact mem_complFinset_iff.mp (complOrderIso S' _).2 hmem'
  let f₂ : Fin (d₁ + d₂ - 2 - (embedLeftDot d₂ hd₁ hd₂ S hlast).card) → Fin (d₁ + d₂ - 2) :=
    fun r ↦ if h : r.1 < d₁ - S.card - 1 then
      ⟨(complOrderIso S' (finCongr (by rw [hS'card]; omega) ⟨r.1, h⟩)).1.1, by omega⟩
    else ⟨(d₁ - 1) + (r.1 - (d₁ - S.card - 1)), by omega⟩
  have hf₂_mono : StrictMono f₂ := by
    intro a b hab
    dsimp [f₂]
    split_ifs with ha hb hb
    · simp only [Fin.lt_def] at hab ⊢; exact (complOrderIso S').lt_iff_lt.mpr hab
    · have hlt := ((complOrderIso S' (finCongr (by rw [hS'card]; omega) ⟨a.1, ha⟩)).1).2
      simp only [Fin.lt_def]; omega
    · exfalso; simp only [Fin.lt_def] at hab; omega
    · simp only [Fin.lt_def] at hab ⊢; omega
  have hf₂_mem : ∀ r, f₂ r ∈ complFinset (embedLeftDot d₂ hd₁ hd₂ S hlast) := by
    intro r
    dsimp [f₂, embedLeftDot]
    split_ifs with hr
    · rw [mem_complFinset_iff, Finset.mem_map]
      rintro ⟨s, -, hs⟩
      have hmem' : (complOrderIso S' (finCongr (by rw [hS'card]; omega) ⟨r.1, hr⟩)).1 ∈ S' :=
        Finset.mem_map.mpr ⟨s, Finset.mem_univ s, Fin.ext (Fin.mk.inj hs)⟩
      exact mem_complFinset_iff.mp (complOrderIso S' _).2 hmem'
    · rw [mem_complFinset_iff, Finset.mem_map]
      rintro ⟨s, -, hs⟩
      have hne : s.1 ≠ ⟨d₁ - 1, by omega⟩ := fun h ↦ hlast (h ▸ s.2)
      have hlt : s.1.1 < d₁ - 1 := Nat.lt_of_le_of_ne (by omega) (Fin.val_ne_of_ne hne)
      have hval : s.1.1 = (d₁ - 1) + (r.1 - (d₁ - S.card - 1)) := Fin.mk.inj hs
      omega
  refine ⟨funext fun l ↦ ?_, fun j ↦ ?_⟩
  · simp only [Function.comp_apply, finCongr_apply]
    obtain ⟨l', hl⟩ : ∃ l' : Fin ((d₁ - 1) + 1), l = ⟨l'.1, by omega⟩ :=
      ⟨Fin.cast (by omega : d₁ = (d₁ - 1) + 1) l, Fin.ext rfl⟩
    have hcast : ∀ x : Fin ((d₁ - 1) + 1),
        Fin.cast (by omega : d₁ = (d₁ - 1) + 1) ⟨x.1, by omega⟩ = x := fun _ ↦ Fin.ext rfl
    rw [hl, hcast]
    refine Fin.lastCases ?_ (fun r ↦ ?_) l'
    · simp only [Fin.snoc_last]
      have hl_eq : (⟨(Fin.last (d₁ - 1)).1, by omega⟩ : Fin d₁) =
          f₁ ⟨d₁ - S.card - 1, by omega⟩ := by
        ext
        dsimp [f₁]
        have hlastIdx : (⟨d₁ - S.card - 1, by omega⟩ : Fin ((d₁ - S.card - 1) + 1)) =
            Fin.last (d₁ - S.card - 1) := Fin.ext rfl
        rw [hlastIdx, Fin.lastCases_last]
      rw [hl_eq, splitInsert_apply_of_orderIso S rfl f₁ hf₁_mono hf₁_mem]
      simp only [Function.comp_apply, finCongr_apply]
      have hlast' : (Fin.cast (by omega : d₁ - S.card = (d₁ - S.card - 1) + 1)
          (Fin.cast (by omega : d₁ - S.card = d₁ - S.card)
            (⟨d₁ - S.card - 1, by omega⟩ : Fin (d₁ - S.card)))) =
          Fin.last (d₁ - S.card - 1) := Fin.ext rfl
      rw [hlast', Fin.snoc_last]
    · simp only [Fin.snoc_castSucc]
      by_cases hrS' : r ∈ S'
      · rcases Finset.mem_map.mp hrS' with ⟨s, -, hrs⟩
        have hrs' : s.1.1 = r.1 := Fin.mk.inj hrs
        have hlS : (⟨(Fin.castSucc r).1, by omega⟩ : Fin d₁) ∈ S := by
          have : (⟨(Fin.castSucc r).1, by omega⟩ : Fin d₁) = s.1 := Fin.ext hrs'.symm
          exact this ▸ s.2
        have hrE : (⟨r.1, by omega⟩ : Fin (d₁ + d₂ - 2)) ∈ embedLeftDot d₂ hd₁ hd₂ S hlast :=
          Finset.mem_map.mpr ⟨s, Finset.mem_univ s, Fin.ext hrs'⟩
        rw [splitInsert_apply_of_mem S _ _ hlS,
          splitInsert_apply_of_mem (embedLeftDot d₂ hd₁ hd₂ S hlast) _ _ hrE]
        dsimp [x']; congr 1; apply Subtype.ext
        have hch := (Finset.mem_map.mp hrE).choose_spec.2
        ext; exact (congrArg Fin.val hch).symm
      · have hr_compl : r ∈ complFinset S' := mem_complFinset_iff.mpr hrS'
        let m := (complOrderIso S').symm ⟨r, hr_compl⟩
        have hm_lt : m.1 < d₁ - S.card - 1 := by have := m.2; omega
        have hr_val : r.1 = (complOrderIso S' m).1.1 :=
          congrArg (fun p : complFinset S' ↦ p.1.1)
            ((complOrderIso S').apply_symm_apply ⟨r, hr_compl⟩).symm
        have hl_eq : (⟨(Fin.castSucc r).1, by omega⟩ : Fin d₁) =
            f₁ ⟨m.1, by omega⟩ := by
          ext; dsimp [f₁]
          rw [show (⟨m.1, by omega⟩ : Fin ((d₁ - S.card - 1) + 1)) =
            (⟨m.1, hm_lt⟩ : Fin (d₁ - S.card - 1)).castSucc from Fin.ext rfl,
            Fin.lastCases_castSucc]
          simp [hr_val]
        rw [hl_eq, splitInsert_apply_of_orderIso S rfl f₁ hf₁_mono hf₁_mem]
        have hrE_eq : (⟨r.1, by omega⟩ : Fin (d₁ + d₂ - 2)) =
            f₂ ⟨m.1, by omega⟩ := by
          ext; dsimp [f₂]; split_ifs; simp [hr_val]
        rw [hrE_eq,
          splitInsert_apply_of_orderIso (embedLeftDot d₂ hd₁ hd₂ S hlast) rfl f₂ hf₂_mono hf₂_mem]
        simp only [Function.comp_apply, finCongr_apply]
        have hm_cast : (Fin.cast (by omega : d₁ - S.card = (d₁ - S.card - 1) + 1)
            (Fin.cast (by omega : d₁ - S.card = d₁ - S.card)
              (⟨m.1, by omega⟩ : Fin (d₁ - S.card)))) =
            (⟨m.1, hm_lt⟩ : Fin (d₁ - S.card - 1)).castSucc := Fin.ext rfl
        rw [hm_cast, Fin.snoc_castSucc]
        congr 1
  · have hj_eq : (⟨(d₁ - 1) + j.1, by omega⟩ : Fin (d₁ + d₂ - 2)) =
        f₂ ⟨(d₁ - S.card - 1) + j.1, by omega⟩ := by
      ext
      simp only [f₂, show ¬ (d₁ - S.card - 1 + j.1 < d₁ - S.card - 1) by omega, ↓reduceDIte]
      omega
    rw [hj_eq,
      splitInsert_apply_of_orderIso (embedLeftDot d₂ hd₁ hd₂ S hlast) rfl f₂ hf₂_mono hf₂_mem]
    simp [finCongr_apply]

end InterrelationsAux

end Papers.arxiv_2303_17278
