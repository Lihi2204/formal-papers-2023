module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamar Friedmann, Phil Hanlon, Michelle L.
   Wachs, "A New Presentation for Specht Modules with Distinct Parts", arXiv:2307.00587,
   https://arxiv.org/abs/2307.00587, DOI: https://doi.org/10.37236/12554. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_00587.Eigenvalues

import PaperLib.RepresentationTheory.Symmetric.GarnirPresentation
import TauCeti.GroupTheory.Perm.SumCongr
import TauCeti.RepresentationTheory.AsAlgebraHom
import TauCeti.RepresentationTheory.CharacterTable.Determined
import TauCeti.RepresentationTheory.Rep.DirectSum.Character
import TauCeti.RepresentationTheory.Symmetric.Specht.Comparison
import TauCeti.RepresentationTheory.Symmetric.Symmetrizer

/-!
# Specht-Summand Generator $r_t f_t v_T$ in $V_{n,m}$

For integers $i \le m \le n$, this file establishes the column-stabilizer factorization
$c_t v_T = n!(m-i)!i!\, f_t v_T$, defines the Specht-summand generator
$r_t f_t v_T \in V_{n,m}$, proves its basis-coordinate expansion and
$\langle r_t f_t v_T, v_T \rangle = 1$, and shows that over any characteristic-zero field `k`,
$r_t f_t v_T$ belongs to an irreducible subrepresentation of $V_{n,m}$ isomorphic to
$S^{2^i 1^{n+m-2i}}$.

## Main declarations

* `Papers.arxiv_2307_00587.eigRt`, `Papers.arxiv_2307_00587.mem_eigRt_iff`: row stabilizer
  $R_t$ of `eigTableau hm hi` in $S_{n+m}$.
* `Papers.arxiv_2307_00587.eigFt`, `Papers.arxiv_2307_00587.mem_eigFt_iff`: coset
  representatives $F_t \subseteq C_t$.
* `Papers.arxiv_2307_00587.eigRfvT`: the vector $r_t f_t v_T \in V_{n,m}$.
* `Papers.arxiv_2307_00587.basisCoeff_eigRfvT_eq_sum`: basis expansion of $r_t f_t v_T$.
* `Papers.arxiv_2307_00587.basisCoeff_eigRfvT_T0`: $\langle r_t f_t v_T, v_T \rangle = 1$.
* `Papers.arxiv_2307_00587.eigRfvT_mem_spechtSubrep`: containment of $r_t f_t v_T$ in an
  irreducible subrepresentation of $V_{n,m}$ isomorphic to $S^{2^i 1^{n+m-2i}}$.

## Source correspondence

* `Papers.arxiv_2307_00587.eigRfvT`, `Papers.arxiv_2307_00587.basisCoeff_eigRfvT_T0`,
  `Papers.arxiv_2307_00587.eigRfvT_mem_spechtSubrep`: equation `\label{cfeq}` and the first half
  of the proof of Theorem `\label{eigens}` in `arXiv:2307.00587`.

## Formalization Notes

* None.
-/

public section

open scoped BigOperators TensorProduct

namespace Papers.arxiv_2307_00587

open CategoryTheory TauCeti

/-! ### Factorization $C_t = F_t \cdot H_t$ and equation `\label{cfeq}` -/

/-- The row stabilizer $R_t$ of `eigTableau hm hi`, transferred to `Equiv.Perm (Fin (n + m))`. -/
noncomputable def eigRt {n m i : ℕ} (hm : m ≤ n) (hi : i ≤ m) :
    Finset (Equiv.Perm (Fin (n + m))) := by
  classical
  exact Finset.univ.filter fun α ↦
    (finCongr (card_twoColumnIdxDiagram hm hi)).symm.permCongr α ∈
      YoungTableau.rowSubgroup (eigTableau hm hi)

/-- Membership in `eigRt hm hi`. -/
theorem mem_eigRt_iff {n m i : ℕ} (hm : m ≤ n) (hi : i ≤ m) (α : Equiv.Perm (Fin (n + m))) :
    α ∈ eigRt hm hi ↔
      (finCongr (card_twoColumnIdxDiagram hm hi)).symm.permCongr α ∈
        YoungTableau.rowSubgroup (eigTableau hm hi) := by
  classical
  simp [eigRt]

private noncomputable def eigCt {n m i : ℕ} (hm : m ≤ n) (hi : i ≤ m) :
    Finset (Equiv.Perm (Fin (n + m))) := by
  classical
  exact Finset.univ.filter fun β ↦
    (finCongr (card_twoColumnIdxDiagram hm hi)).symm.permCongr β ∈
      YoungTableau.colSubgroup (eigTableau hm hi)

/-- The set $F_t$ of permutations in $C_t$ fixing $\{n, \dots, n + i - 1\}$ and strictly
increasing on $\{0, \dots, n - 1\}$ and on $\{n + i, \dots, n + m - 1\}$. -/
def eigFt (n m i : ℕ) : Finset (Equiv.Perm (Fin (n + m))) :=
  Finset.univ.filter fun σ ↦
    (∀ x : Fin (n + m), n ≤ (x : ℕ) → (x : ℕ) < n + i → σ x = x) ∧
    (∀ x y : Fin (n + m), (x : ℕ) < (y : ℕ) → (y : ℕ) < n → σ x < σ y) ∧
    (∀ x y : Fin (n + m), n + i ≤ (x : ℕ) → (x : ℕ) < (y : ℕ) → σ x < σ y)

/-- Membership in `eigFt n m i`. -/
theorem mem_eigFt_iff {n m i : ℕ} (σ : Equiv.Perm (Fin (n + m))) :
    σ ∈ eigFt n m i ↔
      (∀ x : Fin (n + m), n ≤ (x : ℕ) → (x : ℕ) < n + i → σ x = x) ∧
      (∀ x y : Fin (n + m), (x : ℕ) < (y : ℕ) → (y : ℕ) < n → σ x < σ y) ∧
      (∀ x y : Fin (n + m), n + i ≤ (x : ℕ) → (x : ℕ) < (y : ℕ) → σ x < σ y) := by
  simp [eigFt]

private def eigHt (n m i : ℕ) : Finset (Equiv.Perm (Fin (n + m))) :=
  Finset.univ.filter fun τ ↦
    (∀ x : Fin (n + m), (x : ℕ) < n → (τ x : ℕ) < n) ∧
    (∀ x : Fin (n + m), n ≤ (x : ℕ) → (x : ℕ) < n + i → n ≤ (τ x : ℕ) ∧ (τ x : ℕ) < n + i) ∧
    (∀ x : Fin (n + m), n + i ≤ (x : ℕ) → n + i ≤ (τ x : ℕ))

private theorem card_eigHt {n m i : ℕ} (hi : i ≤ m) :
    (eigHt n m i).card = n.factorial * (m - i).factorial * i.factorial := by
  let eFin : Fin (n + m) ≃ Fin n ⊕ (Fin i ⊕ Fin (m - i)) :=
    (finCongr (by omega : n + m = n + (i + (m - i)))).trans
      (finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm))
  have heFin_inl : ∀ a : Fin n, (eFin.symm (Sum.inl a) : ℕ) = a.1 := fun a ↦ by
    simp [eFin]
  have heFin_inrl : ∀ b : Fin i, (eFin.symm (Sum.inr (Sum.inl b)) : ℕ) = n + b.1 := fun b ↦ by
    simp [eFin]
  have heFin_inrr : ∀ c : Fin (m - i),
      (eFin.symm (Sum.inr (Sum.inr c)) : ℕ) = n + i + c.1 := fun c ↦ by
    simp [eFin, Nat.add_assoc]
  have hbij : (eigHt n m i).card =
      (Finset.univ :
        Finset (Equiv.Perm (Fin n) × Equiv.Perm (Fin (m - i)) × Equiv.Perm (Fin i))).card := by
    symm
    refine Finset.card_bij
      (fun p _ ↦ eFin.symm.permCongr (Equiv.Perm.sumCongr p.1 (Equiv.Perm.sumCongr p.2.2 p.2.1)))
      ?_ ?_ ?_
    · rintro ⟨p₁, p₂, p₃⟩ _
      rw [eigHt, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
      · intro x hx
        have h : eFin x = Sum.inl ⟨x.1, hx⟩ :=
          eFin.symm.injective (Fin.ext (by simp [heFin_inl]))
        simp [Equiv.permCongr_apply, h, heFin_inl]
      · intro x hx1 hx2
        have h : eFin x = Sum.inr (Sum.inl ⟨x.1 - n, by omega⟩) :=
          eFin.symm.injective (Fin.ext (by simp [heFin_inrl]; omega))
        simp only [Equiv.permCongr_apply, Equiv.symm_symm, h, Equiv.Perm.sumCongr_apply,
          Sum.map_inr, Sum.map_inl, heFin_inrl]
        omega
      · intro x hx1
        have h : eFin x = Sum.inr (Sum.inr ⟨x.1 - (n + i), by omega⟩) :=
          eFin.symm.injective (Fin.ext (by simp [heFin_inrr]; omega))
        simp only [Equiv.permCongr_apply, Equiv.symm_symm, h, Equiv.Perm.sumCongr_apply,
          Sum.map_inr, heFin_inrr]
        omega
    · rintro ⟨p₁, p₂, p₃⟩ _ ⟨q₁, q₂, q₃⟩ _ h
      have h' := (Equiv.permCongr eFin.symm).injective h
      refine Prod.ext (Equiv.ext fun a ↦ ?_)
        (Prod.ext (Equiv.ext fun c ↦ ?_) (Equiv.ext fun b ↦ ?_))
      · have := Equiv.congr_fun h' (Sum.inl a); simpa using this
      · have := Equiv.congr_fun h' (Sum.inr (Sum.inr c)); simpa using this
      · have := Equiv.congr_fun h' (Sum.inr (Sum.inl b)); simpa using this
    · intro τ hτ
      rw [eigHt, Finset.mem_filter] at hτ
      obtain ⟨_, hA, hC, hB⟩ := hτ
      have hA_inv : ∀ x : Fin (n + m), (x : ℕ) < n → (τ⁻¹ x : ℕ) < n := fun x hx ↦ by
        by_contra hge
        by_cases hlt : (τ⁻¹ x : ℕ) < n + i
        · have := (hC (τ⁻¹ x) (by omega) hlt).1; simp at this; omega
        · have := hB (τ⁻¹ x) (by omega); simp at this; omega
      have hC_inv : ∀ x : Fin (n + m), n ≤ (x : ℕ) → (x : ℕ) < n + i →
          n ≤ (τ⁻¹ x : ℕ) ∧ (τ⁻¹ x : ℕ) < n + i := fun x h1 h2 ↦ by
        by_contra hnot
        by_cases hlt : (τ⁻¹ x : ℕ) < n
        · have := hA (τ⁻¹ x) hlt; simp at this; omega
        · have := hB (τ⁻¹ x) (by omega); simp at this; omega
      have hB_inv : ∀ x : Fin (n + m), n + i ≤ (x : ℕ) → n + i ≤ (τ⁻¹ x : ℕ) := fun x h1 ↦ by
        by_contra hlt
        by_cases hlt' : (τ⁻¹ x : ℕ) < n
        · have := hA (τ⁻¹ x) hlt'; simp at this; omega
        · have := (hC (τ⁻¹ x) (by omega) (by omega)).2; simp at this; omega
      let p₁ : Equiv.Perm (Fin n) :=
        { toFun := fun a ↦ ⟨(τ ⟨a.1, by omega⟩ : ℕ), hA ⟨a.1, by omega⟩ a.2⟩
          invFun := fun a ↦ ⟨(τ⁻¹ ⟨a.1, by omega⟩ : ℕ), hA_inv ⟨a.1, by omega⟩ a.2⟩
          left_inv := fun a ↦ Fin.ext (by simp)
          right_inv := fun a ↦ Fin.ext (by simp) }
      let p₃ : Equiv.Perm (Fin i) :=
        { toFun := fun b ↦ ⟨(τ ⟨n + b.1, by omega⟩ : ℕ) - n, by
            have := hC ⟨n + b.1, by omega⟩ (Nat.le_add_right n b.1) (Nat.add_lt_add_left b.2 n)
            omega⟩
          invFun := fun b ↦ ⟨(τ⁻¹ ⟨n + b.1, by omega⟩ : ℕ) - n, by
            have := hC_inv ⟨n + b.1, by omega⟩ (Nat.le_add_right n b.1) (Nat.add_lt_add_left b.2 n)
            omega⟩
          left_inv := fun b ↦ Fin.ext (by
            have h := (hC ⟨n + b.1, by omega⟩ (Nat.le_add_right n b.1)
              (Nat.add_lt_add_left b.2 n)).1
            have heq : (⟨n + ((τ ⟨n + b.1, by omega⟩ : ℕ) - n), by omega⟩ : Fin (n + m)) =
                τ ⟨n + b.1, by omega⟩ := Fin.ext (by dsimp; omega)
            change (τ⁻¹ ⟨n + ((τ ⟨n + b.1, by omega⟩ : ℕ) - n), by omega⟩ : ℕ) - n = b.1
            rw [heq]; simp)
          right_inv := fun b ↦ Fin.ext (by
            have h : n ≤ (τ⁻¹ ⟨n + b.1, by omega⟩ : ℕ) :=
              (hC_inv ⟨n + b.1, by omega⟩ (Nat.le_add_right n b.1) (Nat.add_lt_add_left b.2 n)).1
            have heq : (⟨n + ((τ⁻¹ ⟨n + b.1, by omega⟩ : ℕ) - n), by omega⟩ : Fin (n + m)) =
                τ⁻¹ ⟨n + b.1, by omega⟩ := Fin.ext (by
                  change n + ((τ⁻¹ ⟨n + b.1, by omega⟩ : ℕ) - n) = (τ⁻¹ ⟨n + b.1, by omega⟩ : ℕ)
                  omega)
            change (τ ⟨n + ((τ⁻¹ ⟨n + b.1, by omega⟩ : ℕ) - n), by omega⟩ : ℕ) - n = b.1
            rw [heq]; simp) }
      let p₂ : Equiv.Perm (Fin (m - i)) :=
        { toFun := fun c ↦ ⟨(τ ⟨n + i + c.1, by omega⟩ : ℕ) - (n + i), by
            have := hB ⟨n + i + c.1, by omega⟩ (Nat.le_add_right (n + i) c.1); omega⟩
          invFun := fun c ↦ ⟨(τ⁻¹ ⟨n + i + c.1, by omega⟩ : ℕ) - (n + i), by
            have := hB_inv ⟨n + i + c.1, by omega⟩ (Nat.le_add_right (n + i) c.1); omega⟩
          left_inv := fun c ↦ Fin.ext (by
            have h := hB ⟨n + i + c.1, by omega⟩ (Nat.le_add_right (n + i) c.1)
            have heq : (⟨n + i + ((τ ⟨n + i + c.1, by omega⟩ : ℕ) - (n + i)), by omega⟩ :
                Fin (n + m)) = τ ⟨n + i + c.1, by omega⟩ := Fin.ext (by dsimp; omega)
            change (τ⁻¹ ⟨n + i + ((τ ⟨n + i + c.1, by omega⟩ : ℕ) - (n + i)), by omega⟩ : ℕ) -
              (n + i) = c.1
            rw [heq]; simp)
          right_inv := fun c ↦ Fin.ext (by
            have h : n + i ≤ (τ⁻¹ ⟨n + i + c.1, by omega⟩ : ℕ) :=
              hB_inv ⟨n + i + c.1, by omega⟩ (Nat.le_add_right (n + i) c.1)
            have heq : (⟨n + i + ((τ⁻¹ ⟨n + i + c.1, by omega⟩ : ℕ) - (n + i)), by omega⟩ :
                Fin (n + m)) = τ⁻¹ ⟨n + i + c.1, by omega⟩ := Fin.ext (by
                  change n + i + ((τ⁻¹ ⟨n + i + c.1, by omega⟩ : ℕ) - (n + i)) =
                    (τ⁻¹ ⟨n + i + c.1, by omega⟩ : ℕ)
                  omega)
            change (τ ⟨n + i + ((τ⁻¹ ⟨n + i + c.1, by omega⟩ : ℕ) - (n + i)), by omega⟩ : ℕ) -
              (n + i) = c.1
            rw [heq]; simp) }
      refine ⟨(p₁, p₂, p₃), Finset.mem_univ _, Equiv.ext fun x ↦ ?_⟩
      by_cases h1 : (x : ℕ) < n
      · have hx : eFin x = Sum.inl ⟨x.1, h1⟩ :=
          eFin.symm.injective (Fin.ext (by simp [heFin_inl]))
        exact Fin.ext (by simp [Equiv.permCongr_apply, hx, heFin_inl, p₁])
      · by_cases h2 : (x : ℕ) < n + i
        · have hx : eFin x = Sum.inr (Sum.inl ⟨x.1 - n, by omega⟩) :=
            eFin.symm.injective (Fin.ext (by simp [heFin_inrl]; omega))
          have hge := (hC x (by omega) h2).1
          have hx' : (⟨n + (x.1 - n), by omega⟩ : Fin (n + m)) = x := Fin.ext (by dsimp; omega)
          exact Fin.ext (by simp [Equiv.permCongr_apply, hx, heFin_inrl, p₃, hx']; omega)
        · have hx : eFin x = Sum.inr (Sum.inr ⟨x.1 - (n + i), by omega⟩) :=
            eFin.symm.injective (Fin.ext (by simp [heFin_inrr]; omega))
          have hge := hB x (by omega)
          have hx' : (⟨n + i + (x.1 - (n + i)), by omega⟩ : Fin (n + m)) = x :=
            Fin.ext (by dsimp; omega)
          exact Fin.ext (by simp [Equiv.permCongr_apply, hx, heFin_inrr, p₂, hx']; omega)
  rw [hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_perm,
    Fintype.card_perm, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
    mul_assoc]

private theorem eigCt_sum_eq_double_sum {α : Type*} [AddCommMonoid α] {n m i : ℕ}
    (hm : m ≤ n) (hi : i ≤ m) (F : Equiv.Perm (Fin (n + m)) → α) :
    ∑ β ∈ eigCt hm hi, F β = ∑ σ ∈ eigFt n m i, ∑ τ ∈ eigHt n m i, F (σ * τ) := by
  classical
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ ↦ p.1 * p.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨σ, τ⟩ hp
    rw [Finset.mem_product, eigFt, eigHt, Finset.mem_filter, Finset.mem_filter] at hp
    dsimp only at hp
    simp only [eigCt, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, (mem_colSubgroup_eigTableau_iff hm hi _).mpr fun x ↦ ?_⟩
    have hCτ : (n ≤ (τ x : ℕ) ∧ (τ x : ℕ) < n + i) ↔ (n ≤ (x : ℕ) ∧ (x : ℕ) < n + i) := by
      constructor
      · intro h
        by_contra hnot
        by_cases hlt : (x : ℕ) < n
        · have := hp.2.2.1 x hlt; omega
        · have := hp.2.2.2.2 x (by omega); omega
      · intro h; exact hp.2.2.2.1 x h.1 h.2
    have hCσ : ∀ y : Fin (n + m),
        (n ≤ (σ y : ℕ) ∧ (σ y : ℕ) < n + i) ↔ (n ≤ (y : ℕ) ∧ (y : ℕ) < n + i) := fun y ↦ by
      constructor
      · intro hy
        have hfix := hp.1.2.1 (σ y) hy.1 hy.2
        have hyeq : σ y = y := σ.injective hfix
        rwa [← hyeq]
      · intro hy
        rw [hp.1.2.1 y hy.1 hy.2]
        exact hy
    exact (hCσ (τ x)).trans hCτ
  · rintro ⟨σ₁, τ₁⟩ h1 ⟨σ₂, τ₂⟩ h2 hmul
    rw [Finset.mem_product, eigFt, eigHt, Finset.mem_filter, Finset.mem_filter] at h1 h2
    dsimp only at h1 h2 hmul
    have hσeq : σ₁ = σ₂ := by
      let SA : Finset (Fin (n + m)) := (T0Finset n m).image σ₁
      have hSA_card : SA.card = n := by
        rw [Finset.card_image_of_injective _ σ₁.injective, card_T0Finset]
      have hSA2 : ∀ r : Fin n, σ₂ (Fin.castAdd m r) ∈ SA := by
        intro r
        have h1' : (τ₁ * τ₂⁻¹) (Fin.castAdd m r) ∈ T0Finset n m := by
          rw [mem_T0Finset]
          have hinv : (τ₂⁻¹ (Fin.castAdd m r) : ℕ) < n := by
            by_contra hge
            by_cases hlt : (τ₂⁻¹ (Fin.castAdd m r) : ℕ) < n + i
            · have := (h2.2.2.2.1 (τ₂⁻¹ (Fin.castAdd m r)) (by omega) hlt).1
              simp at this; omega
            · have := h2.2.2.2.2 (τ₂⁻¹ (Fin.castAdd m r)) (by omega); simp at this; omega
          exact h1.2.2.1 _ hinv
        refine Finset.mem_image.mpr ⟨(τ₁ * τ₂⁻¹) (Fin.castAdd m r), h1', ?_⟩
        have := Equiv.congr_fun hmul (τ₂⁻¹ (Fin.castAdd m r))
        simpa [Equiv.Perm.mul_apply] using this
      have hA_eq : ∀ r : Fin n, σ₁ (Fin.castAdd m r) = σ₂ (Fin.castAdd m r) := fun r ↦ by
        have hu1 := congrFun (Finset.orderEmbOfFin_unique hSA_card
          (f := fun a : Fin n ↦ σ₁ (Fin.castAdd m a))
          (fun a ↦ Finset.mem_image_of_mem _ (mem_T0Finset.mpr a.2))
          (fun a b hab ↦ h1.1.2.2.1 _ _ hab b.2)) r
        have hu2 := congrFun (Finset.orderEmbOfFin_unique hSA_card
          (f := fun a : Fin n ↦ σ₂ (Fin.castAdd m a)) hSA2
          (fun a b hab ↦ h2.1.2.2.1 _ _ hab b.2)) r
        exact hu1.trans hu2.symm
      let SB0 : Finset (Fin (n + m)) := Finset.univ.filter fun x ↦ n + i ≤ (x : ℕ)
      have hSB0_card : SB0.card = m - i := by
        have heq : SB0 = Finset.univ.image (fun c : Fin (m - i) ↦ (⟨n + i + c.1, by omega⟩ :
            Fin (n + m))) := by
          ext x
          simp only [SB0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hx; exact ⟨⟨x.1 - (n + i), by omega⟩, Fin.ext (by dsimp; omega)⟩
          · rintro ⟨c, rfl⟩; simp
        rw [heq, Finset.card_image_of_injective _ (fun a b h ↦
          Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)),
          Finset.card_univ, Fintype.card_fin]
      let SB : Finset (Fin (n + m)) := SB0.image σ₁
      have hSB_card : SB.card = m - i := by
        rw [Finset.card_image_of_injective _ σ₁.injective, hSB0_card]
      have hSB2 : ∀ c : Fin (m - i), σ₂ ⟨n + i + c.1, by omega⟩ ∈ SB := by
        intro c
        have h1' : (τ₁ * τ₂⁻¹) ⟨n + i + c.1, by omega⟩ ∈ SB0 := by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          have hinv : n + i ≤ (τ₂⁻¹ ⟨n + i + c.1, by omega⟩ : ℕ) := by
            by_contra hlt
            by_cases hlt' : (τ₂⁻¹ ⟨n + i + c.1, by omega⟩ : ℕ) < n
            · have := h2.2.2.1 (τ₂⁻¹ ⟨n + i + c.1, by omega⟩) hlt'; simp at this; omega
            · have := (h2.2.2.2.1 (τ₂⁻¹ ⟨n + i + c.1, by omega⟩) (by omega) (by omega)).2
              simp at this
          exact h1.2.2.2.2 _ hinv
        refine Finset.mem_image.mpr ⟨(τ₁ * τ₂⁻¹) ⟨n + i + c.1, by omega⟩, h1', ?_⟩
        have := Equiv.congr_fun hmul (τ₂⁻¹ ⟨n + i + c.1, by omega⟩)
        simpa [Equiv.Perm.mul_apply] using this
      have hB_eq : ∀ c : Fin (m - i),
          σ₁ ⟨n + i + c.1, by omega⟩ = σ₂ ⟨n + i + c.1, by omega⟩ := fun c ↦ by
        have hu1 := congrFun (Finset.orderEmbOfFin_unique hSB_card
          (f := fun a : Fin (m - i) ↦ σ₁ ⟨n + i + a.1, by omega⟩)
          (fun a ↦ Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩))
          (fun a b hab ↦ h1.1.2.2.2 _ _ (Nat.le_add_right (n + i) a.1)
            (Nat.add_lt_add_left hab (n + i)))) c
        have hu2 := congrFun (Finset.orderEmbOfFin_unique hSB_card
          (f := fun a : Fin (m - i) ↦ σ₂ ⟨n + i + a.1, by omega⟩) hSB2
          (fun a b hab ↦ h2.1.2.2.2 _ _ (Nat.le_add_right (n + i) a.1)
            (Nat.add_lt_add_left hab (n + i)))) c
        exact hu1.trans hu2.symm
      ext x
      by_cases hx1 : (x : ℕ) < n
      · exact congrArg Fin.val (hA_eq ⟨x.1, hx1⟩)
      · by_cases hx2 : (x : ℕ) < n + i
        · rw [h1.1.2.1 x (by omega) hx2, h2.1.2.1 x (by omega) hx2]
        · have hx' : (⟨n + i + (x.1 - (n + i)), by omega⟩ : Fin (n + m)) = x :=
            Fin.ext (by dsimp; omega)
          have hb := hB_eq ⟨x.1 - (n + i), by omega⟩
          rw [hx'] at hb
          exact congrArg Fin.val hb
    subst hσeq
    exact Prod.ext rfl (mul_left_cancel hmul)
  · intro β hβ
    rw [eigCt, Finset.mem_filter] at hβ
    have hCβ := (mem_colSubgroup_eigTableau_iff hm hi β).mp hβ.2
    let A := T0Finset n m
    let B : Finset (Fin (n + m)) := Finset.univ.filter fun x ↦ n + i ≤ (x : ℕ)
    have hB_card : B.card = m - i := by
      have heq : B = Finset.univ.image (fun c : Fin (m - i) ↦ (⟨n + i + c.1, by omega⟩ :
          Fin (n + m))) := by
        ext x
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hx; exact ⟨⟨x.1 - (n + i), by omega⟩, Fin.ext (by dsimp; omega)⟩
        · rintro ⟨c, rfl⟩; simp
      rw [heq, Finset.card_image_of_injective _ (fun a b h ↦
        Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)),
        Finset.card_univ, Fintype.card_fin]
    let βA := A.image β
    let βB := B.image β
    have hβA_card : βA.card = n := by
      rw [Finset.card_image_of_injective _ β.injective, card_T0Finset]
    have hβB_card : βB.card = m - i := by
      rw [Finset.card_image_of_injective _ β.injective, hB_card]
    let fσ : Fin (n + m) → Fin (n + m) := fun x ↦
      if h1 : (x : ℕ) < n then βA.orderEmbOfFin hβA_card ⟨x.1, h1⟩
      else if h2 : (x : ℕ) < n + i then x
      else βB.orderEmbOfFin hβB_card ⟨x.1 - (n + i), by omega⟩
    have hfσ_inj : Function.Injective fσ := by
      intro x y hxy
      dsimp only [fσ] at hxy
      by_cases hx1 : (x : ℕ) < n <;> by_cases hy1 : (y : ℕ) < n
      · simp only [hx1, hy1, ↓reduceDIte] at hxy
        have := (βA.orderEmbOfFin hβA_card).injective hxy
        exact Fin.ext (by simpa using congrArg Fin.val this)
      · by_cases hy2 : (y : ℕ) < n + i
        · simp only [hx1, hy1, hy2, ↓reduceDIte] at hxy
          exfalso
          have hmem := Finset.orderEmbOfFin_mem βA hβA_card ⟨x.1, hx1⟩
          rw [hxy] at hmem
          rcases Finset.mem_image.mp hmem with ⟨z, hz, hzy⟩
          have hzC := (hCβ z).mp (by rw [hzy]; omega)
          rw [mem_T0Finset] at hz; omega
        · simp only [hx1, hy1, hy2, ↓reduceDIte] at hxy
          exfalso
          have hmem1 := Finset.orderEmbOfFin_mem βA hβA_card ⟨x.1, hx1⟩
          have hmem2 := Finset.orderEmbOfFin_mem βB hβB_card ⟨y.1 - (n + i), by omega⟩
          rw [hxy] at hmem1
          rcases Finset.mem_image.mp hmem1 with ⟨z1, hz1, hz1'⟩
          rcases Finset.mem_image.mp hmem2 with ⟨z2, hz2, hz2'⟩
          have hzeq := β.injective (hz1'.trans hz2'.symm)
          rw [hzeq, mem_T0Finset] at hz1
          rw [Finset.mem_filter] at hz2; omega
      · by_cases hx2 : (x : ℕ) < n + i
        · simp only [hx1, hx2, hy1, ↓reduceDIte] at hxy
          exfalso
          have hmem := Finset.orderEmbOfFin_mem βA hβA_card ⟨y.1, hy1⟩
          rw [← hxy] at hmem
          rcases Finset.mem_image.mp hmem with ⟨z, hz, hzx⟩
          have hzC := (hCβ z).mp (by rw [hzx]; omega)
          rw [mem_T0Finset] at hz; omega
        · simp only [hx1, hx2, hy1, ↓reduceDIte] at hxy
          exfalso
          have hmem1 := Finset.orderEmbOfFin_mem βB hβB_card ⟨x.1 - (n + i), by omega⟩
          have hmem2 := Finset.orderEmbOfFin_mem βA hβA_card ⟨y.1, hy1⟩
          rw [hxy] at hmem1
          rcases Finset.mem_image.mp hmem1 with ⟨z1, hz1, hz1'⟩
          rcases Finset.mem_image.mp hmem2 with ⟨z2, hz2, hz2'⟩
          have hzeq := β.injective (hz1'.trans hz2'.symm)
          rw [hzeq, Finset.mem_filter] at hz1
          rw [mem_T0Finset] at hz2; omega
      · by_cases hx2 : (x : ℕ) < n + i <;> by_cases hy2 : (y : ℕ) < n + i
        · simp only [hx1, hx2, hy1, hy2, ↓reduceDIte] at hxy
          exact hxy
        · simp only [hx1, hx2, hy1, hy2, ↓reduceDIte] at hxy
          exfalso
          have hmem := Finset.orderEmbOfFin_mem βB hβB_card ⟨y.1 - (n + i), by omega⟩
          rw [← hxy] at hmem
          rcases Finset.mem_image.mp hmem with ⟨z, hz, hzx⟩
          have hzC := (hCβ z).mp (by rw [hzx]; omega)
          rw [Finset.mem_filter] at hz; omega
        · simp only [hx1, hx2, hy1, hy2, ↓reduceDIte] at hxy
          exfalso
          have hmem := Finset.orderEmbOfFin_mem βB hβB_card ⟨x.1 - (n + i), by omega⟩
          rw [hxy] at hmem
          rcases Finset.mem_image.mp hmem with ⟨z, hz, hzy⟩
          have hzC := (hCβ z).mp (by rw [hzy]; omega)
          rw [Finset.mem_filter] at hz; omega
        · simp only [hx1, hx2, hy1, hy2, ↓reduceDIte] at hxy
          have := (βB.orderEmbOfFin hβB_card).injective hxy
          exact Fin.ext (by have := congrArg Fin.val this; dsimp at this; omega)
    let σ : Equiv.Perm (Fin (n + m)) :=
      Equiv.ofBijective fσ ((Fintype.bijective_iff_injective_and_card fσ).mpr ⟨hfσ_inj, rfl⟩)
    let τ : Equiv.Perm (Fin (n + m)) := σ⁻¹ * β
    have hσ_mem : σ ∈ eigFt n m i := by
      rw [eigFt, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun x h1 h2 ↦ ?_, fun x y hxy hy ↦ ?_, fun x y hx hxy ↦ ?_⟩
      · change fσ x = x; simp [fσ, show ¬ ((x : ℕ) < n) by omega, h2]
      · change fσ x < fσ y
        have hx : (x : ℕ) < n := lt_trans hxy hy
        simp only [fσ, hx, hy, ↓reduceDIte]
        exact (βA.orderEmbOfFin hβA_card).lt_iff_lt.mpr hxy
      · change fσ x < fσ y
        have hx1 : ¬ ((x : ℕ) < n) := by omega
        have hx2 : ¬ ((x : ℕ) < n + i) := by omega
        have hy1 : ¬ ((y : ℕ) < n) := by omega
        have hy2 : ¬ ((y : ℕ) < n + i) := by omega
        simp only [fσ, hx1, hx2, hy1, hy2, ↓reduceDIte]
        exact (βB.orderEmbOfFin hβB_card).lt_iff_lt.mpr
          (by change x.1 - (n + i) < y.1 - (n + i); omega)
    have hτ_mem : τ ∈ eigHt n m i := by
      rw [eigHt, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun x hx ↦ ?_, fun x h1 h2 ↦ ?_, fun x hx ↦ ?_⟩
      · have hβx : β x ∈ βA := Finset.mem_image_of_mem β (mem_T0Finset.mpr hx)
        let r := (βA.orderIsoOfFin hβA_card).symm ⟨β x, hβx⟩
        have hσr : σ (Fin.castAdd m r) = β x := by
          change fσ (Fin.castAdd m r) = β x
          simp only [fσ, Fin.val_castAdd, r.2, ↓reduceDIte, ← Finset.coe_orderIsoOfFin_apply]
          exact congrArg Subtype.val (OrderIso.apply_symm_apply _ _)
        have hτx : τ x = Fin.castAdd m r := σ.injective (by simp [τ, hσr])
        rw [hτx]; exact r.2
      · have hβx := (hCβ x).mpr ⟨h1, h2⟩
        have hσx : σ (β x) = β x := by
          change fσ (β x) = β x
          simp [fσ, show ¬ ((β x : ℕ) < n) by omega, hβx.2]
        have hτx : τ x = β x := σ.injective (by simp [τ, hσx])
        rw [hτx]; exact hβx
      · have hβx : β x ∈ βB :=
          Finset.mem_image_of_mem β (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
        let c := (βB.orderIsoOfFin hβB_card).symm ⟨β x, hβx⟩
        have hσc : σ ⟨n + i + c.1, by omega⟩ = β x := by
          change fσ ⟨n + i + c.1, by omega⟩ = β x
          have h1' : ¬ (n + i + c.1 < n) := by omega
          have h2' : ¬ (n + i + c.1 < n + i) := by omega
          simp only [fσ, h1', h2', ↓reduceDIte]
          have hc' : (⟨n + i + c.1 - (n + i), by omega⟩ : Fin (m - i)) = c :=
            Fin.ext (by dsimp; omega)
          rw [hc', ← Finset.coe_orderIsoOfFin_apply]
          exact congrArg Subtype.val (OrderIso.apply_symm_apply _ _)
        have hτx : τ x = ⟨n + i + c.1, by omega⟩ := σ.injective (by simp [τ, hσc])
        rw [hτx]; simp
    exact ⟨(σ, τ), Finset.mem_product.mpr ⟨hσ_mem, hτ_mem⟩, by simp [τ]⟩

/-- The vector $r_t f_t v_T \in V_{n,m}$ generating the Specht summand $S^{2^i 1^{n+m-2i}}$. -/
noncomputable def eigRfvT (k : Type*) [CommRing k] {n m i : ℕ}
    (hm : m ≤ n) (hi : i ≤ m) : twoColumnTabloidSpace k n m :=
  ∑ α ∈ eigRt hm hi, ∑ σ ∈ eigFt n m i,
    ((Equiv.Perm.sign σ : ℤ) : k) • rhoV k hm (α * σ) (vBasisVec k hm (T0Sub n m))

private theorem eigYoungSym_apply_vT (k : Type*) [CommRing k] {n m i : ℕ}
    (hm : m ≤ n) (hi : i ≤ m) :
    let eμ := finCongr (card_twoColumnIdxDiagram hm hi)
    let ρμ : Representation k (Equiv.Perm (Fin (twoColumnIdxDiagram n m i).card))
      (twoColumnTabloidSpace k n m) := (rhoV k hm).comp eμ.permCongrHom.toMonoidHom
    ρμ.asAlgebraHom (YoungTableau.youngSymmetrizer (R := k) (eigTableau hm hi))
        (vBasisVec k hm (T0Sub n m)) =
      ((n.factorial * (m - i).factorial * i.factorial : ℕ) : k) • eigRfvT k hm hi := by
  classical
  intro eμ ρμ
  rw [YoungTableau.youngSymmetrizer_def, map_mul, mul_apply_eq_comp]
  have hcol : ρμ.asAlgebraHom (YoungTableau.columnAntisymmetrizer (R := k) (eigTableau hm hi))
      (vBasisVec k hm (T0Sub n m)) =
      ((n.factorial * (m - i).factorial * i.factorial : ℕ) : k) •
        ∑ σ ∈ eigFt n m i,
          ((Equiv.Perm.sign σ : ℤ) : k) • rhoV k hm σ (vBasisVec k hm (T0Sub n m)) := by
    rw [Representation.asAlgebraHom_eq_sum, LinearMap.sum_apply]
    have hsum1 : ∑ g : Equiv.Perm (Fin (twoColumnIdxDiagram n m i).card),
        ((YoungTableau.columnAntisymmetrizer (R := k) (eigTableau hm hi)).coeff g • ρμ g)
          (vBasisVec k hm (T0Sub n m)) =
        ∑ β ∈ eigCt hm hi,
          ((Equiv.Perm.sign β : ℤ) : k) • rhoV k hm β (vBasisVec k hm (T0Sub n m)) := by
      rw [Fintype.sum_equiv eμ.permCongr _
        (fun β : Equiv.Perm (Fin (n + m)) ↦
          if β ∈ eigCt hm hi then
            ((Equiv.Perm.sign β : ℤ) : k) • rhoV k hm β (vBasisVec k hm (T0Sub n m))
          else 0)]
      · rw [Finset.sum_ite_mem, Finset.univ_inter]
      · intro g
        rw [LinearMap.smul_apply, YoungTableau.columnAntisymmetrizer_coeff]
        have hmem : eμ.permCongr g ∈ eigCt hm hi ↔
            g ∈ YoungTableau.colSubgroup (eigTableau hm hi) := by
          simp [eigCt, eμ]
        have hsign : Equiv.Perm.sign (eμ.permCongr g) = Equiv.Perm.sign g :=
          Equiv.Perm.sign_permCongr eμ g
        have hρ : ρμ g = rhoV k hm (eμ.permCongr g) := rfl
        by_cases h : g ∈ YoungTableau.colSubgroup (eigTableau hm hi) <;>
          simp [h, hmem.mpr, mt hmem.mp, hsign, hρ]
    rw [hsum1, eigCt_sum_eq_double_sum hm hi]
    have hinner : ∀ σ ∈ eigFt n m i,
        ∑ τ ∈ eigHt n m i,
          ((Equiv.Perm.sign (σ * τ) : ℤ) : k) •
            rhoV k hm (σ * τ) (vBasisVec k hm (T0Sub n m)) =
          ((n.factorial * (m - i).factorial * i.factorial : ℕ) : k) •
            (((Equiv.Perm.sign σ : ℤ) : k) • rhoV k hm σ (vBasisVec k hm (T0Sub n m))) := by
      intro σ _
      have hterm : ∀ τ ∈ eigHt n m i,
          ((Equiv.Perm.sign (σ * τ) : ℤ) : k) •
            rhoV k hm (σ * τ) (vBasisVec k hm (T0Sub n m)) =
            ((Equiv.Perm.sign σ : ℤ) : k) • rhoV k hm σ (vBasisVec k hm (T0Sub n m)) := by
        intro τ hτ
        rw [eigHt, Finset.mem_filter] at hτ
        have hpres : ∀ x : Fin (n + m), (x : ℕ) < n ↔ (τ x : ℕ) < n := fun x ↦ by
          refine ⟨hτ.2.1 x, fun hlt ↦ ?_⟩
          by_contra hge
          by_cases h2 : (x : ℕ) < n + i
          · have := (hτ.2.2.1 x (by omega) h2).1; omega
          · have := hτ.2.2.2 x (by omega); omega
        rw [map_mul (rhoV k hm), mul_apply_eq_comp,
          rhoV_apply_vBasisVec_T0_of_preserve k hm τ hpres,
          map_smul, smul_smul, map_mul, Units.val_mul, Int.cast_mul, mul_assoc]
        have hsq : ((Equiv.Perm.sign τ : ℤ) : k) * ((Equiv.Perm.sign τ : ℤ) : k) = 1 := by
          rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
        rw [hsq, mul_one]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_eigHt hi]
      exact (Nat.cast_smul_eq_nsmul k _ _).symm
    rw [Finset.sum_congr rfl hinner, ← Finset.smul_sum]
  have hrow : ∀ w : twoColumnTabloidSpace k n m,
      ρμ.asAlgebraHom (YoungTableau.rowSymmetrizer (R := k) (eigTableau hm hi)) w =
        ∑ α ∈ eigRt hm hi, rhoV k hm α w := by
    intro w
    rw [Representation.asAlgebraHom_eq_sum, LinearMap.sum_apply,
      Fintype.sum_equiv eμ.permCongr _
        (fun α : Equiv.Perm (Fin (n + m)) ↦ if α ∈ eigRt hm hi then rhoV k hm α w else 0)]
    · rw [Finset.sum_ite_mem, Finset.univ_inter]
    · intro g
      rw [LinearMap.smul_apply, YoungTableau.rowSymmetrizer_coeff]
      have hmem : eμ.permCongr g ∈ eigRt hm hi ↔
          g ∈ YoungTableau.rowSubgroup (eigTableau hm hi) := by
        simp [eigRt, eμ]
      have hρ : ρμ g = rhoV k hm (eμ.permCongr g) := rfl
      by_cases h : g ∈ YoungTableau.rowSubgroup (eigTableau hm hi) <;>
        simp [h, hmem.mpr, mt hmem.mp, hρ]
  rw [hcol, map_smul, hrow]
  congr 1
  simp_rw [map_sum, map_smul, eigRfvT]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [map_mul, mul_apply_eq_comp]

/-! ## Nonvanishing of $r_t f_t v_T$ and containment in the Specht summand -/

/-- Basis-coordinate expansion of `eigRfvT k hm hi` along $\{v_S\}$. -/
theorem basisCoeff_eigRfvT_eq_sum (k : Type*) [CommRing k] {n m i : ℕ}
    (hm : m ≤ n) (hi : i ≤ m) (S : {S : Finset (Fin (n + m)) // S.card = n}) :
    basisCoeff k hm (eigRfvT k hm hi) S =
      ∑ α ∈ eigRt hm hi, ∑ σ ∈ eigFt n m i,
        if (T0Finset n m).image (α * σ) = S.1 then
          ((Equiv.Perm.sign σ : ℤ) : k) *
            (-1 : k) ^ (invCount (fun r : Fin n ↦ ((α * σ) (Fin.castAdd m r) : ℕ)) +
              invCount (fun j : Fin m ↦ ((α * σ) (Fin.natAdd n j) : ℕ)))
        else 0 := by
  rw [basisCoeff_def, eigRfvT, map_sum,
    show (∑ x ∈ eigRt hm hi, (vBasis k hm).repr (∑ σ ∈ eigFt n m i,
        ((Equiv.Perm.sign σ : ℤ) : k) • rhoV k hm (x * σ) (vBasisVec k hm (T0Sub n m)))) S =
      ∑ x ∈ eigRt hm hi, (vBasis k hm).repr (∑ σ ∈ eigFt n m i,
        ((Equiv.Perm.sign σ : ℤ) : k) • rhoV k hm (x * σ) (vBasisVec k hm (T0Sub n m))) S from
      map_sum (Finsupp.applyAddHom S) _ _]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [map_sum,
    show (∑ x ∈ eigFt n m i, (vBasis k hm).repr
        (((Equiv.Perm.sign x : ℤ) : k) • rhoV k hm (α * x) (vBasisVec k hm (T0Sub n m)))) S =
      ∑ x ∈ eigFt n m i, (vBasis k hm).repr
        (((Equiv.Perm.sign x : ℤ) : k) • rhoV k hm (α * x) (vBasisVec k hm (T0Sub n m))) S from
      map_sum (Finsupp.applyAddHom S) _ _]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
  have h := basisCoeff_rhoV_apply_vBasisVec_T0 k hm (α * σ) S
  rw [basisCoeff_def] at h
  rw [h]
  split_ifs <;> simp

/-- The coordinate $\langle r_t f_t v_T, v_T \rangle$ equals `1`. -/
theorem basisCoeff_eigRfvT_T0 (k : Type*) [CommRing k] {n m i : ℕ}
    (hm : m ≤ n) (hi : i ≤ m) :
    basisCoeff k hm (eigRfvT k hm hi) (T0Sub n m) = 1 := by
  classical
  rw [basisCoeff_eigRfvT_eq_sum]
  have h1Rt : (1 : Equiv.Perm (Fin (n + m))) ∈ eigRt hm hi := by
    simp only [eigRt, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by simp⟩
  have h1Ft : (1 : Equiv.Perm (Fin (n + m))) ∈ eigFt n m i := by
    simp only [eigFt, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, fun _ _ _ ↦ rfl, fun _ _ h _ ↦ h, fun _ _ _ h ↦ h⟩
  have huniq : ∀ α ∈ eigRt hm hi, ∀ σ ∈ eigFt n m i,
      (T0Finset n m).image (α * σ) = (T0Sub n m).1 → α = 1 ∧ σ = 1 := by
    intro α hα σ hσ himg
    simp only [eigRt, Finset.mem_filter] at hα
    have hαR := (mem_rowSubgroup_eigTableau_iff hm hi α).mp hα.2
    simp only [eigFt, Finset.mem_filter] at hσ
    obtain ⟨_, hσfix, hσA, hσB⟩ := hσ
    have hα1 : α = 1 := by
      have hC : ∀ x : Fin (n + m), n ≤ (x : ℕ) → (x : ℕ) < n + i → α x = x := by
        intro x hx1 hx2
        have hnot : (α * σ) x ∉ (T0Finset n m).image (α * σ) := by
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨y, hy, hyx⟩
          have heq := (α * σ).injective hyx
          rw [heq, mem_T0Finset] at hy; omega
        rw [himg, coe_T0Sub, mem_T0Finset] at hnot
        rw [Equiv.Perm.mul_apply, hσfix x hx1 hx2] at hnot
        rcases (hαR x).2.2.1 ⟨hx1, hx2⟩ with h | h
        · exact Fin.ext h
        · exfalso; omega
      ext x
      by_cases h1 : (x : ℕ) < i
      · rcases (hαR x).1 h1 with h | h
        · exact h
        · exfalso
          have hx' : (⟨n + x.1, by omega⟩ : Fin (n + m)) = α x := Fin.ext h.symm
          have hfx := hC ⟨n + x.1, by omega⟩ (Nat.le_add_right n x.1) (by simp; omega)
          have := congrArg Fin.val (α.injective (hfx.trans hx'))
          dsimp at this; omega
      · by_cases h2 : (x : ℕ) < n
        · exact congrArg Fin.val ((hαR x).2.1 ⟨by omega, h2⟩)
        · by_cases h3 : (x : ℕ) < n + i
          · exact congrArg Fin.val (hC x (by omega) h3)
          · exact congrArg Fin.val ((hαR x).2.2.2 (by omega))
    subst hα1
    rw [one_mul] at himg
    have hσA_eq : ∀ r : Fin n, σ (Fin.castAdd m r) = Fin.castAdd m r := fun r ↦ by
      have hmem : ∀ a : Fin n, σ (Fin.castAdd m a) ∈ T0Finset n m := fun a ↦ by
        rw [← coe_T0Sub, ← himg]
        exact Finset.mem_image_of_mem σ (mem_T0Finset.mpr a.2)
      have hu := congrFun (Finset.orderEmbOfFin_unique (card_T0Finset n m) hmem
        (fun a b hab ↦ hσA _ _ hab b.2)) r
      rwa [orderEmbOfFin_T0Finset] at hu
    let B : Finset (Fin (n + m)) := Finset.univ.filter fun x ↦ n + i ≤ (x : ℕ)
    have hB_card : B.card = m - i := by
      have heq : B = Finset.univ.image
          (fun c : Fin (m - i) ↦ (⟨n + i + c.1, by omega⟩ : Fin (n + m))) := by
        ext x
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun hx ↦ ⟨⟨x.1 - (n + i), by omega⟩, Fin.ext (by dsimp; omega)⟩,
          fun ⟨c, hc⟩ ↦ by rw [← hc]; simp⟩
      rw [heq, Finset.card_image_of_injective _ (fun a b h ↦
        Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)),
        Finset.card_univ, Fintype.card_fin]
    have hσB_eq : ∀ c : Fin (m - i),
        σ ⟨n + i + c.1, by omega⟩ = ⟨n + i + c.1, by omega⟩ := fun c ↦ by
      have hmem1 : ∀ a : Fin (m - i), σ ⟨n + i + a.1, by omega⟩ ∈ B := fun a ↦ by
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
        by_contra hlt
        by_cases h1 : (σ ⟨n + i + a.1, by omega⟩ : ℕ) < n
        · have := congrArg Fin.val (σ.injective ((hσA_eq ⟨_, h1⟩).trans (Fin.ext rfl)))
          dsimp at this; omega
        · have := congrArg Fin.val (σ.injective (hσfix (σ ⟨n + i + a.1, by omega⟩)
            (by omega) (by omega)))
          dsimp at this; omega
      have hmem2 : ∀ a : Fin (m - i), (⟨n + i + a.1, by omega⟩ : Fin (n + m)) ∈ B := fun a ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right _ _⟩
      have hu1 := congrFun (Finset.orderEmbOfFin_unique hB_card hmem1
        (fun a b hab ↦ hσB _ _ (Nat.le_add_right _ _) (by
          have : a.1 < b.1 := hab; exact Nat.add_lt_add_left this (n + i)))) c
      have hu2 := congrFun (Finset.orderEmbOfFin_unique hB_card hmem2
        (fun a b hab ↦ Fin.lt_def.mpr (by
          have : a.1 < b.1 := hab; dsimp; omega))) c
      exact hu1.trans hu2.symm
    refine ⟨rfl, Equiv.ext fun x ↦ ?_⟩
    by_cases h1 : (x : ℕ) < n
    · exact hσA_eq ⟨x.1, h1⟩
    · by_cases h2 : (x : ℕ) < n + i
      · exact hσfix x (by omega) h2
      · have hx : (⟨n + i + (x.1 - (n + i)), by omega⟩ : Fin (n + m)) = x :=
          Fin.ext (by dsimp; omega)
        have hb := hσB_eq ⟨x.1 - (n + i), by omega⟩
        rwa [hx] at hb
  rw [Finset.sum_eq_single_of_mem 1 h1Rt]
  · rw [Finset.sum_eq_single_of_mem 1 h1Ft]
    · have himg : (T0Finset n m).image
          (((1 : Equiv.Perm (Fin (n + m))) * (1 : Equiv.Perm (Fin (n + m)))) :
            Equiv.Perm (Fin (n + m))) = (T0Sub n m).1 := by
        simp [coe_T0Sub]
      have hi1 : invCount (fun r : Fin n ↦ (((1 : Equiv.Perm (Fin (n + m))) * 1)
          (Fin.castAdd m r) : ℕ)) = 0 := by
        rw [invCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro ⟨a, b⟩ _ ⟨h1, h2⟩
        have ha : a.1 < b.1 := h1; simp at h2; omega
      have hi2 : invCount (fun j : Fin m ↦ (((1 : Equiv.Perm (Fin (n + m))) * 1)
          (Fin.natAdd n j) : ℕ)) = 0 := by
        rw [invCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro ⟨a, b⟩ _ ⟨h1, h2⟩
        have ha : a.1 < b.1 := h1; simp at h2; omega
      rw [ite_eq_left himg, hi1, hi2, map_one, Units.val_one, Int.cast_one, add_zero, pow_zero,
        mul_one]
    · intro σ hσ hne
      rw [ite_eq_right_iff]; intro himg; exact absurd (huniq 1 h1Rt σ hσ himg).2 hne
  · intro α hα hne
    refine Finset.sum_eq_zero fun σ hσ ↦ ?_
    rw [ite_eq_right_iff]; intro himg; exact absurd (huniq α hα σ hσ himg).1 hne

private theorem mapAlgHom_youngSymmetrizer (k : Type*) [Field k] [CharZero k]
    {μ : YoungDiagram} (t : YoungTableau μ) :
    MonoidAlgebra.mapAlgHom (Equiv.Perm (Fin μ.card)) (Algebra.ofId ℚ k)
      (YoungTableau.youngSymmetrizer (R := ℚ) t) =
      YoungTableau.youngSymmetrizer (R := k) t := by
  rw [YoungTableau.youngSymmetrizer_def, YoungTableau.youngSymmetrizer_def, map_mul]
  congr 1
  · ext g
    change (MonoidAlgebra.mapAlgHom (Equiv.Perm (Fin μ.card)) (Algebra.ofId ℚ k)
      (YoungTableau.rowSymmetrizer (R := ℚ) t)).coeff g =
      (YoungTableau.rowSymmetrizer (R := k) t).coeff g
    rw [MonoidAlgebra.coeff_mapAlgHom, YoungTableau.rowSymmetrizer_coeff,
      YoungTableau.rowSymmetrizer_coeff]
    split_ifs <;> simp
  · ext g
    change (MonoidAlgebra.mapAlgHom (Equiv.Perm (Fin μ.card)) (Algebra.ofId ℚ k)
      (YoungTableau.columnAntisymmetrizer (R := ℚ) t)).coeff g =
      (YoungTableau.columnAntisymmetrizer (R := k) t).coeff g
    rw [MonoidAlgebra.coeff_mapAlgHom, YoungTableau.columnAntisymmetrizer_coeff,
      YoungTableau.columnAntisymmetrizer_coeff]
    split_ifs <;> simp

private theorem character_spechtIdealBaseChange_eq (k : Type*) [Field k] [CharZero k]
    {n m i : ℕ} (hm : m ≤ n) (hi : i ≤ m) :
    let eμ := finCongr (card_twoColumnIdxDiagram hm hi)
    (FDRep.of ((Representation.baseChange k
        (YoungTableau.spechtIdealRep (eigTableau hm hi)).ρ).comp
      eμ.symm.permCongrHom.toMonoidHom)).character =
      (spechtModule (R := k) (twoColumnIdxPartition hm hi)).character := by
  intro eμ
  ext π
  rw [FDRep.character_of, ← FDRep.character_ρ]
  change (Representation.baseChange k (YoungTableau.spechtIdealRep (eigTableau hm hi)).ρ).character
      (eμ.symm.permCongr π) = _
  rw [Representation.character_baseChange,
    YoungTableau.character_spechtIdeal_eq_spechtSubrepresentation,
    ← congrFun (Representation.char_iso
      (FDRep.isoToEquiv (spechtModuleBaseChangeIsoSpechtModule k (twoColumnIdxPartition hm hi)))) π]
  rw [FDRep.character_ρ, spechtModuleBaseChange_def, FDRep.of_ρ', FDRep.character_of,
    Representation.character_baseChange]
  congr 1
  have hD : YoungDiagram.ofPartition (twoColumnIdxPartition hm hi) = twoColumnIdxDiagram n m i :=
    ofPartition_twoColumnIdxPartition hm hi
  suffices ∀ (D E : YoungDiagram) (h : D = E) (hD' : D.card = n + m) (hE' : E.card = n + m),
      (spechtSubrepresentation (R := ℚ) D).toRepresentation.character
          ((finCongr hD').symm.permCongr π) =
        (spechtSubrepresentation (R := ℚ) E).toRepresentation.character
          ((finCongr hE').symm.permCongr π) by
    exact (this _ _ hD (YoungDiagram.card_ofPartition _) (card_twoColumnIdxDiagram hm hi)).symm
  rintro D _ rfl hD' hE'
  rfl

private theorem isIrreducible_of_repEquiv {k G V W : Type*} [Field k] [Group G]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {ρ : Representation k G V} {σ : Representation k G W} (e : Representation.Equiv ρ σ)
    (hρ : Representation.IsIrreducible ρ) : Representation.IsIrreducible σ := by
  have hbot : (⊥ : Subrepresentation σ) ≠ ⊤ := by
    intro h
    have hs := congrArg Subrepresentation.toSubmodule h
    rw [Subrepresentation.toSubmodule_bot, Subrepresentation.toSubmodule_top] at hs
    have : Nontrivial V := hρ.nontrivial
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have h0 : e v ∈ (⊥ : Submodule k W) := hs ▸ Submodule.mem_top
    exact hv (e.toLinearEquiv.injective ((Submodule.mem_bot k).mp h0 |>.trans (map_zero _).symm))
  have : Nontrivial (Subrepresentation σ) := ⟨⟨⊥, ⊤, hbot⟩⟩
  refine ⟨fun U ↦ ?_⟩
  let U' : Subrepresentation ρ :=
    { toSubmodule := U.toSubmodule.comap e.toLinearEquiv.toLinearMap
      apply_mem_toSubmodule := fun g v hv ↦ by
        change e (ρ g v) ∈ U.toSubmodule
        have hc := LinearMap.congr_fun (e.isIntertwining' g) v
        rw [LinearMap.comp_apply, LinearMap.comp_apply] at hc
        change e.toLinearEquiv (ρ g v) ∈ U.toSubmodule
        rw [← LinearEquiv.coe_toLinearMap, hc]
        exact U.apply_mem_toSubmodule g hv }
  rcases hρ.eq_bot_or_eq_top U' with hbot' | htop'
  · left
    apply Subrepresentation.toSubmodule_injective
    rw [Subrepresentation.toSubmodule_bot, eq_bot_iff]
    intro w hw
    have h0 : e.symm w ∈ U'.toSubmodule := by
      change e (e.symm w) ∈ U.toSubmodule; simpa using hw
    rw [hbot', Subrepresentation.toSubmodule_bot, Submodule.mem_bot] at h0
    rw [Submodule.mem_bot]
    exact e.toLinearEquiv.symm.injective (h0.trans (map_zero _).symm)
  · right
    apply Subrepresentation.toSubmodule_injective
    rw [Subrepresentation.toSubmodule_top, eq_top_iff]
    intro w _
    have hmem : e.symm w ∈ U'.toSubmodule := by
      rw [htop', Subrepresentation.toSubmodule_top]; exact Submodule.mem_top
    simpa [U'] using hmem

/-- Over any characteristic-zero field `k`, the vector `eigRfvT k hm hi` lies in an irreducible
subrepresentation of $V_{n,m}$ isomorphic to $S^{2^i 1^{n+m-2i}}_k$. -/
theorem eigRfvT_mem_spechtSubrep (k : Type*) [Field k] [CharZero k] {n m i : ℕ}
    (hm : m ≤ n) (hi : i ≤ m) :
    ∃ (W : Subrepresentation (twoColumnTabloidRep k n m)),
      Representation.IsIrreducible W.toRepresentation ∧
      Nonempty (FDRep.of (W.toRepresentation.comp
          (twoColumnCardEquiv hm).symm.permCongrHom.toMonoidHom) ≅
        spechtModule (R := k) (twoColumnIdxPartition hm hi)) ∧
      eigRfvT k hm hi ∈ W.toSubmodule := by
  let t := eigTableau hm hi
  let eμ := finCongr (card_twoColumnIdxDiagram hm hi)
  let ρμ : Representation k (Equiv.Perm (Fin (twoColumnIdxDiagram n m i).card))
      (twoColumnTabloidSpace k n m) := (rhoV k hm).comp eμ.permCongrHom.toMonoidHom
  let fQ : YoungTableau.spechtIdeal t →ₗ[ℚ] twoColumnTabloidSpace k n m :=
    { toFun := fun x ↦
        ρμ.asAlgebraHom (MonoidAlgebra.mapAlgHom _ (Algebra.ofId ℚ k) x.1)
          (vBasisVec k hm (T0Sub n m))
      map_add' := fun x y ↦ by simp
      map_smul' := fun q x ↦ by
        change ρμ.asAlgebraHom (MonoidAlgebra.mapAlgHom _ (Algebra.ofId ℚ k) (q • x.1)) _ = _
        rw [map_smul, ← IsScalarTower.algebraMap_smul k q, map_smul, LinearMap.smul_apply,
          IsScalarTower.algebraMap_smul]; rfl }
  let Φlin : (k ⊗[ℚ] YoungTableau.spechtIdeal t) →ₗ[k] twoColumnTabloidSpace k n m :=
    TensorProduct.AlgebraTensorModule.lift
      { toFun := fun a ↦ a • fQ
        map_add' := fun a b ↦ by ext x; simp [add_smul]
        map_smul' := fun r a ↦ by ext x; simp [smul_smul] }
  let S_id := FDRep.of ((Representation.baseChange k (YoungTableau.spechtIdealRep t).ρ).comp
    eμ.symm.permCongrHom.toMonoidHom)
  have hΦ_inter : ∀ σ : Equiv.Perm (Fin (n + m)),
      Φlin ∘ₗ S_id.ρ σ = rhoV k hm σ ∘ₗ Φlin := by
    intro σ
    apply LinearMap.ext
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul a x =>
      change Φlin ((Representation.baseChange k (YoungTableau.spechtIdealRep t).ρ
        (eμ.symm.permCongr σ)) (a ⊗ₜ[ℚ] x)) = rhoV k hm σ (Φlin (a ⊗ₜ[ℚ] x))
      rw [Representation.baseChange_apply, LinearMap.baseChange_tmul]
      change a • fQ ((YoungTableau.spechtIdealRep t).ρ (eμ.symm.permCongr σ) x) =
        rhoV k hm σ (a • fQ x)
      rw [map_smul]
      congr 1
      change ρμ.asAlgebraHom (MonoidAlgebra.mapAlgHom _ (Algebra.ofId ℚ k)
          (((YoungTableau.spechtIdealRep t).ρ (eμ.symm.permCongr σ) x :
            MonoidAlgebra ℚ (Equiv.Perm (Fin (twoColumnIdxDiagram n m i).card))))) _ =
        rhoV k hm σ (fQ x)
      rw [YoungTableau.spechtIdealRep_ρ_apply_coe, map_mul, MonoidAlgebra.mapAlgHom_single,
        map_one, map_mul, mul_apply_eq_comp, Representation.asAlgebraHom_single_one]
      have hρ : ρμ (eμ.symm.permCongr σ) = rhoV k hm σ := by
        change rhoV k hm (eμ.permCongr (eμ.symm.permCongr σ)) = rhoV k hm σ
        have hcancel : eμ.permCongr (eμ.symm.permCongr σ) = σ := by
          ext y; simp [Equiv.permCongr_apply]
        rw [hcancel]
      rw [hρ]
      rfl
    | add z₁ z₂ ih₁ ih₂ =>
      simp only [LinearMap.comp_apply, map_add] at ih₁ ih₂ ⊢; rw [ih₁, ih₂]
  have hΦ_val : Φlin (1 ⊗ₜ[ℚ] ⟨YoungTableau.youngSymmetrizer (R := ℚ) t,
      YoungTableau.youngSymmetrizer_mem_spechtIdeal t⟩) =
      ((n.factorial * (m - i).factorial * i.factorial : ℕ) : k) • eigRfvT k hm hi := by
    change (1 : k) • fQ ⟨YoungTableau.youngSymmetrizer (R := ℚ) t, _⟩ = _
    rw [one_smul]
    change ρμ.asAlgebraHom (MonoidAlgebra.mapAlgHom _ (Algebra.ofId ℚ k)
      (YoungTableau.youngSymmetrizer (R := ℚ) t)) (vBasisVec k hm (T0Sub n m)) = _
    rw [mapAlgHom_youngSymmetrizer]
    exact eigYoungSym_apply_vT k hm hi
  have hfac_ne : ((n.factorial * (m - i).factorial * i.factorial : ℕ) : k) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by positivity)
  have hrf_ne : eigRfvT k hm hi ≠ 0 := by
    intro h0
    have hc := basisCoeff_eigRfvT_T0 k hm hi
    rw [h0, basisCoeff_def, map_zero, Finsupp.zero_apply] at hc
    exact zero_ne_one hc
  have hΦ_ne : Φlin ≠ 0 := by
    intro h0
    have hv := congrArg (fun f ↦ f (1 ⊗ₜ[ℚ] ⟨YoungTableau.youngSymmetrizer (R := ℚ) t,
      YoungTableau.youngSymmetrizer_mem_spechtIdeal t⟩)) h0
    rw [hΦ_val, LinearMap.zero_apply, smul_eq_zero] at hv
    exact hv.elim hfac_ne hrf_ne
  obtain ⟨isoS⟩ := FDRep.nonempty_iso_of_character_eq S_id
    (spechtModule (R := k) (twoColumnIdxPartition hm hi))
    (character_spechtIdealBaseChange_eq k hm hi)
  have hirr_S : Representation.IsIrreducible S_id.ρ :=
    isIrreducible_of_repEquiv (FDRep.isoToEquiv isoS).symm
      (isIrreducible_spechtModule k (twoColumnIdxPartition hm hi))
  have hker_bot : LinearMap.ker Φlin = ⊥ := by
    let K : Subrepresentation S_id.ρ :=
      { toSubmodule := LinearMap.ker Φlin
        apply_mem_toSubmodule := fun σ v hv ↦ by
          rw [LinearMap.mem_ker] at hv ⊢
          have hc := LinearMap.congr_fun (hΦ_inter σ) v
          rw [LinearMap.comp_apply, LinearMap.comp_apply] at hc
          rw [hc, hv, map_zero] }
    rcases hirr_S.eq_bot_or_eq_top K with hbot | htop
    · exact (congrArg Subrepresentation.toSubmodule hbot).trans Subrepresentation.toSubmodule_bot
    · exfalso
      apply hΦ_ne
      apply LinearMap.ext fun v ↦ ?_
      have hv : v ∈ K.toSubmodule := by
        rw [htop, Subrepresentation.toSubmodule_top]; exact Submodule.mem_top
      exact LinearMap.mem_ker.mp hv
  let W : Subrepresentation (twoColumnTabloidRep k n m) :=
    { toSubmodule := LinearMap.range Φlin
      apply_mem_toSubmodule := fun σ _ ⟨v, hv⟩ ↦ by
        refine ⟨S_id.ρ ((twoColumnCardEquiv hm).permCongr σ) v, ?_⟩
        have hc := LinearMap.congr_fun (hΦ_inter ((twoColumnCardEquiv hm).permCongr σ)) v
        rw [LinearMap.comp_apply, LinearMap.comp_apply, hv] at hc
        rw [hc, rhoV_apply]
        have hcancel : (twoColumnCardEquiv hm).symm.permCongr
            ((twoColumnCardEquiv hm).permCongr σ) = σ := by
          ext x; simp [Equiv.permCongr_apply]
        rw [hcancel] }
  let eW : Representation.Equiv S_id.ρ
      (W.toRepresentation.comp (twoColumnCardEquiv hm).symm.permCongrHom.toMonoidHom) :=
    { toLinearEquiv := LinearEquiv.ofInjective Φlin (LinearMap.ker_eq_bot.mp hker_bot)
      isIntertwining' := fun σ ↦ by
        apply LinearMap.ext fun v ↦ Subtype.ext ?_
        have hc := LinearMap.congr_fun (hΦ_inter σ) v
        rw [LinearMap.comp_apply, LinearMap.comp_apply, rhoV_apply] at hc
        exact hc }
  have hirr_Wfd : Representation.IsIrreducible
      (W.toRepresentation.comp (twoColumnCardEquiv hm).symm.permCongrHom.toMonoidHom) :=
    isIrreducible_of_repEquiv eW hirr_S
  have hirr_W : Representation.IsIrreducible W.toRepresentation := by
    have hbot_ne : (⊥ : Subrepresentation W.toRepresentation) ≠ ⊤ := by
      intro h
      have hs := congrArg Subrepresentation.toSubmodule h
      rw [Subrepresentation.toSubmodule_bot, Subrepresentation.toSubmodule_top] at hs
      have : Nontrivial W.toSubmodule := hirr_Wfd.nontrivial
      obtain ⟨x, hx⟩ := exists_ne (0 : W.toSubmodule)
      have hx0 : x ∈ (⊥ : Submodule k W.toSubmodule) := hs ▸ Submodule.mem_top
      exact hx ((Submodule.mem_bot k).mp hx0)
    have : Nontrivial (Subrepresentation W.toRepresentation) := ⟨⟨⊥, ⊤, hbot_ne⟩⟩
    refine ⟨fun U ↦ ?_⟩
    let U' : Subrepresentation
        (W.toRepresentation.comp (twoColumnCardEquiv hm).symm.permCongrHom.toMonoidHom) :=
      { toSubmodule := U.toSubmodule
        apply_mem_toSubmodule := fun σ v hv ↦ U.apply_mem_toSubmodule _ hv }
    rcases hirr_Wfd.eq_bot_or_eq_top U' with hbot | htop
    · left
      exact Subrepresentation.toSubmodule_injective
        ((congrArg Subrepresentation.toSubmodule hbot).trans Subrepresentation.toSubmodule_bot)
    · right
      exact Subrepresentation.toSubmodule_injective
        ((congrArg Subrepresentation.toSubmodule htop).trans Subrepresentation.toSubmodule_top)
  refine ⟨W, hirr_W, ⟨(LinearEquiv.toFDRepIso eW.toLinearEquiv
    (fun σ x ↦ LinearMap.congr_fun (eW.isIntertwining' σ) x)).symm ≪≫ isoS⟩, ?_⟩
  have hmem : ((n.factorial * (m - i).factorial * i.factorial : ℕ) : k) • eigRfvT k hm hi ∈
      W.toSubmodule :=
    ⟨1 ⊗ₜ[ℚ] ⟨YoungTableau.youngSymmetrizer (R := ℚ) t,
      YoungTableau.youngSymmetrizer_mem_spechtIdeal t⟩, hΦ_val⟩
  have hmem' := W.toSubmodule.smul_mem
    (((n.factorial * (m - i).factorial * i.factorial : ℕ) : k)⁻¹) hmem
  rwa [smul_smul, inv_mul_cancel₀ hfac_ne, one_smul] at hmem'

end Papers.arxiv_2307_00587
