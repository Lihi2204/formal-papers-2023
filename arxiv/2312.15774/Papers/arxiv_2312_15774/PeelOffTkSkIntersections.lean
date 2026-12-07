module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yueqi Sheng, Qiang Wu, "Central limit
   theorem of overlap for the mean field Ghatak–Sherrington model", arXiv:2312.15774 (v2),
   https://arxiv.org/abs/2312.15774, DOI: https://doi.org/10.1063/5.0213436. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_15774.PeelOffTkSkSymm

import Mathlib.Tactic

/-!
# Off-Diagonal `T_{k,l}` Intersection Lemmas for `T_k, S_k` Derivatives

This module provides the replica-extension, quenched factorization, and `O_N(|s| + 1)`
intersection lemmas needed to peel off off-diagonal `T_{k,l}` pairs inside the `T_k` and `S_k`
cavity derivatives (`arXiv:2312.15774v2`, Section 4.2).
-/

public section

open Finset Filter MeasureTheory
open scoped BigOperators

namespace Papers.arxiv_2312_15774

open ProbabilityTheory

/-! ### 3. Derivative Identities for `T_k` and `S_k` (`\label{derivative T_k}`,
`\label{derivative S_k}`) -/

/-- Internal helper `ovMinusProd` shared across `PeelOffTkSk` modules. -/
noncomputable def ovMinusProd {N S n : ℕ} (hN : 1 ≤ N) (β D h : ℝ)
    (factors : List (BasisIdx n)) (s : Finset (Fin factors.length))
    (σ : Fin (n + 2 * factors.length) → Config N S) : ℝ :=
  ∏ v ∈ s, basisOverlapFactorMinus hN (fixedPointP S β D h) (fixedPointQ S β D h)
    (freshEmb n factors.length) (factors.get v)
    (freshR1 n factors.length v) (freshR2 n factors.length v) σ

lemma ovMinusProd_def {N S n : ℕ} (hN : 1 ≤ N) (β D h : ℝ)
    (factors : List (BasisIdx n)) (s : Finset (Fin factors.length))
    (σ : Fin (n + 2 * factors.length) → Config N S) :
    ovMinusProd hN β D h factors s σ =
      ∏ v ∈ s, basisOverlapFactorMinus hN (fixedPointP S β D h) (fixedPointQ S β D h)
        (freshEmb n factors.length) (factors.get v)
        (freshR1 n factors.length v) (freshR2 n factors.length v) σ := by rfl

/-- Internal helper `ovProd` shared across `PeelOffTkSk` modules. -/
noncomputable def ovProd {N S n : ℕ} (β D h : ℝ)
    (factors : List (BasisIdx n)) (s : Finset (Fin factors.length))
    (σ : Fin (n + 2 * factors.length) → Config N S) : ℝ :=
  ∏ v ∈ s, basisOverlapFactor (fixedPointP S β D h) (fixedPointQ S β D h)
    (freshEmb n factors.length) (factors.get v)
    (freshR1 n factors.length v) (freshR2 n factors.length v) σ

lemma ovProd_def {N S n : ℕ} (β D h : ℝ)
    (factors : List (BasisIdx n)) (s : Finset (Fin factors.length))
    (σ : Fin (n + 2 * factors.length) → Config N S) :
    ovProd β D h factors s σ =
      ∏ v ∈ s, basisOverlapFactor (fixedPointP S β D h) (fixedPointQ S β D h)
        (freshEmb n factors.length) (factors.get v)
        (freshR1 n factors.length v) (freshR2 n factors.length v) σ := by rfl

/-- Internal helper `evalProd` shared across `PeelOffTkSk` modules. -/
noncomputable def evalProd {N S n : ℕ} (β D h : ℝ)
    (factors : List (BasisIdx n)) (s : Finset (Fin factors.length))
    (g : Disorder N) (σ : Fin n → Config N S) : ℝ :=
  ∏ v ∈ s, basisEvalGen β D h (fixedPointP S β D h) (fixedPointQ S β D h) (factors.get v) g σ

lemma evalProd_def {N S n : ℕ} (β D h : ℝ)
    (factors : List (BasisIdx n)) (s : Finset (Fin factors.length))
    (g : Disorder N) (σ : Fin n → Config N S) :
    evalProd β D h factors s g σ =
      ∏ v ∈ s, basisEvalGen β D h (fixedPointP S β D h) (fixedPointQ S β D h)
        (factors.get v) g σ := by rfl

private lemma basisTkl_comm {N S n : ℕ} (β D h : ℝ) (k l : Fin n) (g : Disorder N)
    (σ : Fin n → Config N S) : basisTkl β D h k l g σ = basisTkl β D h l k g σ := by
  simp only [basisTkl_def]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Internal helper `eM2'` shared across `PeelOffTkSk` modules. -/
def eM2' (M : ℕ) : Fin M ↪ Fin (2 * M) := Fin.castLEEmb (by omega : M ≤ 2 * M)

lemma eM2'_def (M : ℕ) (x : Fin M) : (eM2' M x).1 = x.1 := by rfl

/-- Internal helper `shiftM'` shared across `PeelOffTkSk` modules. -/
def shiftM' (M : ℕ) (z : Fin M) : Fin (2 * M) := ⟨M + z.1, by omega⟩

lemma shiftM'_def (M : ℕ) (z : Fin M) : (shiftM' M z).1 = M + z.1 := by rfl

lemma eM2'_ne_shiftM' {M : ℕ} (x y : Fin M) : eM2' M x ≠ shiftM' M y := fun h0 ↦ by
  have hv := congrArg Fin.val h0; dsimp [eM2', shiftM'] at hv; omega

lemma shiftM'_inj {M : ℕ} {x y : Fin M} (h : shiftM' M x = shiftM' M y) : x = y :=
  Fin.ext (by have hv := congrArg Fin.val h; dsimp [shiftM'] at hv; omega)

/-- Internal helper `snocEmb` shared across `PeelOffTkSk` modules. -/
def snocEmb {n M : ℕ} (e : Fin n ↪ Fin M) {y : Fin M} (hy : y ∉ Set.range e) :
    Fin (n + 1) ↪ Fin M :=
  ⟨Fin.lastCases y (⇑e), fun a ↦ Fin.lastCases
    (Fin.lastCases (fun _ ↦ rfl) fun b' h ↦ False.elim (hy ⟨b', by simpa using h.symm⟩))
    (fun a' ↦ Fin.lastCases (fun h ↦ False.elim (hy ⟨a', by simpa using h⟩))
      fun _ h ↦ congrArg Fin.castSucc (e.injective (by simpa using h))) a⟩

@[simp] lemma snocEmb_castSucc {n M : ℕ} (e : Fin n ↪ Fin M) {y : Fin M}
    (hy : y ∉ Set.range e) (k : Fin n) : snocEmb e hy k.castSucc = e k := by
  change Fin.lastCases y (⇑e) k.castSucc = e k; exact Fin.lastCases_castSucc k

@[simp] lemma snocEmb_last {n M : ℕ} (e : Fin n ↪ Fin M) {y : Fin M}
    (hy : y ∉ Set.range e) : snocEmb e hy (Fin.last n) = y := by
  change Fin.lastCases y (⇑e) (Fin.last n) = y; exact Fin.lastCases_last

/-- Internal helper `mapCastBasis` shared across `PeelOffTkSk` modules. -/
def mapCastBasis {n : ℕ} : BasisIdx n → BasisIdx (n + 1)
  | .tkl p => .tkl ⟨(p.1.1.castSucc, p.1.2.castSucc), Fin.castSucc_lt_castSucc_iff.mpr p.2⟩
  | .tk k => .tk k.castSucc | .t => .t | .sk k => .sk k.castSucc | .s => .s

lemma basisEvalGen_mapCastBasis {N S n M : ℕ} (β D h p q : ℝ) (e : Fin n ↪ Fin M)
    {y : Fin M} (hy : y ∉ Set.range e) (idx : BasisIdx n) (g : Disorder N)
    (σ : Fin M → Config N S) :
    basisEvalGen β D h p q (mapCastBasis idx) g (σ ∘ snocEmb e hy) =
      basisEvalGen β D h p q idx g (σ ∘ e) := by
  cases idx <;> simp [mapCastBasis, basisTkl_def, basisTk_def, basisSl_def,
    basisTGen_def, basisSGen_def]

lemma mapCastBasis_ne_tkl {n : ℕ} (idx : BasisIdx n) (k : Fin n) :
    mapCastBasis idx ≠ .tkl ⟨(k.castSucc, Fin.last n), Fin.castSucc_lt_last k⟩ := by
  cases idx with
  | tkl pair =>
    intro h0; simp only [mapCastBasis, BasisIdx.tkl.injEq, Subtype.mk.injEq, Prod.mk.injEq] at h0
    exact (Fin.castSucc_lt_last pair.1.2).ne h0.2
  | tk _ | t | sk _ | s => simp [mapCastBasis]

lemma prod_fiber_eq {α β : Type*} [Fintype β] [DecidableEq β]
    (t : Finset α) (f : α → β) (G : β → ℝ) :
    (∏ v ∈ t, G (f v)) = ∏ idx : β, G idx ^ (t.filter fun v ↦ f v = idx).card := by
  rw [← Finset.prod_fiberwise_of_maps_to (s := t) (t := Finset.univ)
    (g := f) (fun _ _ ↦ Finset.mem_univ _)]
  exact Finset.prod_congr rfl fun idx _ ↦ by
    rw [Finset.prod_congr rfl fun v hv ↦ by rw [(Finset.mem_filter.mp hv).2], Finset.prod_const]

lemma fresh_mem_indep {n L : ℕ} {v₀ : Fin L}
    {r : Fin (n + 2 * L)} (hr : r ∈ ({freshR1 n L v₀, freshR2 n L v₀} : Set (Fin (n + 2 * L)))) :
    (∀ k : Fin n, freshEmb n L k ≠ r) ∧
      (∀ v ≠ v₀, freshR1 n L v ≠ r ∧ freshR2 n L v ≠ r) := by
  rcases hr with rfl | rfl
  · exact ⟨fun k h ↦ freshR1_not_range' v₀ ⟨k, h⟩,
      fun v hv ↦ ⟨fun h ↦ hv (freshR1_inj h), (freshR1_ne_freshR2 v₀ v).symm⟩⟩
  · exact ⟨fun k h ↦ freshR2_not_range' v₀ ⟨k, h⟩,
      fun v hv ↦ ⟨freshR1_ne_freshR2 v v₀, fun h ↦ hv (freshR2_inj h)⟩⟩

lemma ovProd_indep_fresh {N S n : ℕ} (β D h : ℝ) (factors : List (BasisIdx n))
    (t : Finset (Fin factors.length)) {v₀ : Fin factors.length} (hv₀ : v₀ ∉ t)
    {r : Fin (n + 2 * factors.length)}
    (hr : r ∈ ({freshR1 n factors.length v₀, freshR2 n factors.length v₀} :
      Set (Fin (n + 2 * factors.length))))
    (σ τ : Fin (n + 2 * factors.length) → Config N S) (hst : ∀ j ≠ r, σ j = τ j) :
    ovProd β D h factors t σ = ovProd β D h factors t τ :=
  Finset.prod_congr rfl fun v hv ↦ basisOverlapFactor_eq_of_comp _ _ (freshEmb n factors.length)
    (factors.get v) σ τ (hst _ ((fresh_mem_indep hr).2 v (fun h0 ↦ hv₀ (h0 ▸ hv))).1)
    (hst _ ((fresh_mem_indep hr).2 v (fun h0 ↦ hv₀ (h0 ▸ hv))).2)
    fun k ↦ hst _ ((fresh_mem_indep hr).1 k)

lemma ovProd_comp_eM2_indep {N S n : ℕ} (β D h : ℝ) (factors : List (BasisIdx n))
    (t : Finset (Fin factors.length)) {v₀ : Fin factors.length} (hv₀ : v₀ ∉ t)
    (z : Fin (n + 2 * factors.length)) :
    let M := n + 2 * factors.length; let eM2 := eM2' M
    (∀ σ τ : Fin (2 * M) → Config N S, (∀ j ≠ eM2 (freshR1 n factors.length v₀), σ j = τ j) →
      ovProd β D h factors t (σ ∘ eM2) = ovProd β D h factors t (τ ∘ eM2)) ∧
    (∀ σ τ : Fin (2 * M) → Config N S, (∀ j ≠ shiftM' M z, σ j = τ j) →
      ovProd β D h factors t (σ ∘ eM2) = ovProd β D h factors t (τ ∘ eM2)) :=
  ⟨fun σ τ hst ↦ ovProd_indep_fresh β D h factors t hv₀ (Set.mem_insert _ _)
      (σ ∘ eM2' _) (τ ∘ eM2' _) fun _ hj ↦ hst _ ((eM2' _).injective.ne hj),
    fun σ τ hst ↦ Finset.prod_congr rfl fun v _ ↦ basisOverlapFactor_eq_of_comp _ _
      (freshEmb n factors.length) (factors.get v) (σ ∘ eM2' _) (τ ∘ eM2' _)
      (hst _ (eM2'_ne_shiftM' _ z)) (hst _ (eM2'_ne_shiftM' _ z))
      fun _ ↦ hst _ (eM2'_ne_shiftM' _ z)⟩

lemma quenchedExpect_extra_prod_basisOverlapFactor {N S n : ℕ} (β D h p q : ℝ)
    (g : Disorder N) (factors : List (BasisIdx n)) (s₁ : Finset (Fin factors.length))
    (Ψ : (Fin (n + 2 * factors.length) → Config N S) → ℝ)
    (hΨ : ∀ v ∈ s₁, ∀ r ∈ ({freshR1 n factors.length v, freshR2 n factors.length v} :
        Set (Fin (n + 2 * factors.length))),
      ∀ σ τ : Fin (n + 2 * factors.length) → Config N S, (∀ j ≠ r, σ j = τ j) → Ψ σ = Ψ τ) :
    quenchedExpect β D h g (fun σ ↦ Ψ σ * ∏ v ∈ s₁, basisOverlapFactor p q
        (freshEmb n factors.length) (factors.get v)
        (freshR1 n factors.length v) (freshR2 n factors.length v) σ) =
      quenchedExpect β D h g (fun σ ↦ Ψ σ * ∏ v ∈ s₁, basisEvalGen β D h p q
        (factors.get v) g (σ ∘ freshEmb n factors.length)) := by
  classical
  let e := freshEmb n factors.length; let r₁ := freshR1 n factors.length
  let r₂ := freshR2 n factors.length
  have hstep : ∀ t₁ t₂ : Finset (Fin factors.length), Disjoint t₁ t₂ → t₁ ⊆ s₁ →
      quenchedExpect β D h g (fun σ ↦ Ψ σ *
          (∏ v ∈ t₁, basisOverlapFactor p q e (factors.get v) (r₁ v) (r₂ v) σ) *
          (∏ v ∈ t₂, basisEvalGen β D h p q (factors.get v) g (σ ∘ e))) =
        quenchedExpect β D h g (fun σ ↦ Ψ σ *
          ∏ v ∈ t₁ ∪ t₂, basisEvalGen β D h p q (factors.get v) g (σ ∘ e)) := by
    intro t₁; induction t₁ using Finset.induction_on with
    | empty => intro t₂ _ _; simp
    | @insert v₀ t₁ hv₀ ih =>
      intro t₂ hdisj hsub
      let Φ : (Fin (n + 2 * factors.length) → Config N S) → ℝ := fun σ ↦
        Ψ σ * (∏ v ∈ t₁, basisOverlapFactor p q e (factors.get v) (r₁ v) (r₂ v) σ) *
          (∏ v ∈ t₂, basisEvalGen β D h p q (factors.get v) g (σ ∘ e))
      have hΦ : ∀ r ∈ ({r₁ v₀, r₂ v₀} : Set (Fin (n + 2 * factors.length))),
          ∀ σ τ, (∀ j ≠ r, σ j = τ j) → Φ σ = Φ τ := fun r hr σ τ hst ↦ by
        have hc : σ ∘ e = τ ∘ e := funext fun k ↦ hst (e k) ((fresh_mem_indep hr).1 k)
        dsimp only [Φ]; rw [hΨ v₀ (hsub (Finset.mem_insert_self v₀ t₁)) r hr σ τ hst, hc]
        congr 2; refine Finset.prod_congr rfl fun v hv ↦ ?_
        have hne : v ≠ v₀ := fun h0 ↦ hv₀ (h0 ▸ hv)
        exact basisOverlapFactor_eq_of_comp p q e (factors.get v) σ τ
          (hst _ ((fresh_mem_indep hr).2 v hne).1) (hst _ ((fresh_mem_indep hr).2 v hne).2)
          (congrFun hc)
      have hL : (fun σ ↦ Ψ σ * (∏ v ∈ insert v₀ t₁, basisOverlapFactor p q e (factors.get v)
          (r₁ v) (r₂ v) σ) * (∏ v ∈ t₂, basisEvalGen β D h p q (factors.get v) g (σ ∘ e))) =
          fun σ ↦ basisOverlapFactor p q e (factors.get v₀) (r₁ v₀) (r₂ v₀) σ * Φ σ := by
        ext σ; rw [Finset.prod_insert hv₀]; dsimp only [Φ]; ring
      have hR : (fun σ ↦ basisEvalGen β D h p q (factors.get v₀) g (σ ∘ e) * Φ σ) =
          fun σ ↦ Ψ σ * (∏ v ∈ t₁, basisOverlapFactor p q e (factors.get v) (r₁ v) (r₂ v) σ) *
            (∏ v ∈ insert v₀ t₂, basisEvalGen β D h p q (factors.get v) g (σ ∘ e)) := by
        ext σ; rw [Finset.prod_insert (Finset.disjoint_left.mp hdisj
          (Finset.mem_insert_self v₀ t₁))]; dsimp only [Φ]; ring
      rw [hL, quenchedExpect_basisEvalGen_mul β D h p q g e (factors.get v₀)
        (freshR1_ne_freshR2 v₀ v₀) (freshR1_not_range' v₀) (freshR2_not_range' v₀) Φ
        (hΦ _ (Set.mem_insert _ _)) (hΦ _ (Set.mem_insert_of_mem _ rfl)), hR,
        ih (insert v₀ t₂) (Finset.disjoint_insert_right.mpr
          ⟨hv₀, (Finset.disjoint_insert_left.mp hdisj).2⟩)
          (Finset.Subset.trans (Finset.subset_insert _ _) hsub), Finset.insert_union,
        Finset.union_insert]
  simpa [mul_assoc] using hstep s₁ ∅ (Finset.disjoint_empty_right s₁) (Finset.Subset.refl s₁)

lemma quenchedExpect_tkl_mul_eq_zero {N S n : ℕ} (β D h : ℝ) (g : Disorder N)
    {k₀ y : Fin n} (hky : k₀ ≠ y) (Ψ : (Fin n → Config N S) → ℝ)
    (hΨ : ∀ σ τ : Fin n → Config N S, (∀ r ≠ y, σ r = τ r) → Ψ σ = Ψ τ) :
    quenchedExpect β D h g (fun σ ↦ basisTkl β D h k₀ y g σ * Ψ σ) = 0 := by
  rw [show (fun σ : Fin n → Config N S ↦ basisTkl β D h k₀ y g σ * Ψ σ) =
      fun σ ↦ (∑ i : Fin N, (Spin.toReal (σ y i) - quenchedSiteMean (S := S) β D h g i) *
        ((Spin.toReal (σ k₀ i) - quenchedSiteMean (S := S) β D h g i) * Ψ σ)) / (N : ℝ) from
      funext fun σ ↦ by
        rw [basisTkl_def, div_mul_eq_mul_div, Finset.sum_mul]
        exact congrArg (· / (N : ℝ)) (Finset.sum_congr rfl fun i _ ↦ by ring),
    quenchedExpect_div_const, quenchedExpect_finset_sum, Finset.sum_eq_zero, zero_div]
  exact fun i _ ↦ quenchedExpect_single_site_sub_mean_mul β D h g y i _ fun σ τ hst ↦ by
    rw [hst k₀ hky, hΨ σ τ hst]

lemma quenchedExpect_tkl_mul_tkl_eq_zero {N S n : ℕ} (β D h : ℝ) (g : Disorder N)
    {k₀ a y : Fin n} (hak : a ≠ k₀) (hay : a ≠ y) (Ψ : (Fin n → Config N S) → ℝ)
    (hΨa : ∀ σ τ : Fin n → Config N S, (∀ r ≠ a, σ r = τ r) → Ψ σ = Ψ τ) :
    quenchedExpect β D h g (fun σ ↦ basisTkl β D h k₀ y g σ * basisTkl β D h a y g σ * Ψ σ) =
      0 := by
  rw [show (fun σ ↦ basisTkl β D h k₀ y g σ * basisTkl β D h a y g σ * Ψ σ) =
      fun σ ↦ basisTkl β D h y a g σ * (basisTkl β D h k₀ y g σ * Ψ σ) from
    funext fun σ ↦ by rw [basisTkl_comm β D h y a]; ring]
  exact quenchedExpect_tkl_mul_eq_zero β D h g hay.symm _ fun σ τ hst ↦ by
    simp only [basisTkl_def, hst k₀ hak.symm, hst y hay.symm]; rw [hΨa σ τ hst]

lemma quenchedExpect_tkl_mul_basisOverlapFactor {N S n M : ℕ} (β D h p q : ℝ)
    (g : Disorder N) (e : Fin n ↪ Fin M) {k₀ : Fin n} {r₁ r₂ y : Fin M}
    (hr : r₁ ≠ r₂) (hr₁ : r₁ ∉ Set.range e) (hr₂ : r₂ ∉ Set.range e)
    (hy : y = r₁ ∨ y = r₂) (idx : BasisIdx n) (hno : ∀ pair, idx ≠ .tkl pair)
    (Ψ : (Fin M → Config N S) → ℝ)
    (hΨ1 : ∀ σ τ, (∀ j ≠ r₁, σ j = τ j) → Ψ σ = Ψ τ)
    (hΨ2 : ∀ σ τ, (∀ j ≠ r₂, σ j = τ j) → Ψ σ = Ψ τ) :
    quenchedExpect β D h g (fun σ ↦
        basisTkl β D h (e k₀) y g σ * basisOverlapFactor p q e idx r₁ r₂ σ * Ψ σ) =
      match idx with
      | .tkl _ => 0
      | .tk k => if y = r₁ then
          -quenchedExpect β D h g (fun σ ↦ basisTkl β D h (e k₀) y g σ * basisTk β D h y g σ * Ψ σ)
        else quenchedExpect β D h g
          (fun σ ↦ basisTkl β D h (e k₀) y g σ * basisTkl β D h (e k) y g σ * Ψ σ)
      | .t =>
        quenchedExpect β D h g (fun σ ↦ basisTkl β D h (e k₀) y g σ * basisTk β D h y g σ * Ψ σ)
      | .sk _ => if y = r₁ then
          -quenchedExpect β D h g (fun σ ↦ basisTkl β D h (e k₀) y g σ * basisSl β D h y g σ * Ψ σ)
        else 0
      | .s => if y = r₁ then
          quenchedExpect β D h g (fun σ ↦ basisTkl β D h (e k₀) y g σ * basisSl β D h y g σ * Ψ σ)
        else 0 := by
  have he1 : ∀ j : Fin n, e j ≠ r₁ := fun j hj ↦ hr₁ ⟨j, hj⟩
  have he2 : ∀ j : Fin n, e j ≠ r₂ := fun j hj ↦ hr₂ ⟨j, hj⟩
  cases idx with
  | tkl pair => exact False.elim (hno pair rfl)
  | tk k =>
    rcases hy with rfl | rfl
    · simp only [↓reduceIte]
      rw [show (fun σ ↦ basisTkl β D h (e k₀) y g σ * basisOverlapFactor p q e (.tk k) y r₂ σ *
          Ψ σ) = fun σ ↦ basisTkl β D h (e k₀) y g σ *
            ((basisTkl β D h (e k) r₂ g σ + basisTk β D h (e k) g σ) * Ψ σ) -
          basisTkl β D h (e k₀) y g σ * basisTkl β D h r₂ y g σ * Ψ σ -
          basisTkl β D h (e k₀) y g σ * basisTk β D h y g σ * Ψ σ from funext fun σ ↦ by
          have h1 := overlap_sub_eq_basis (S := S) β D h q (e k) r₂ g σ
          have h2 := overlap_sub_eq_basis (S := S) β D h q y r₂ g σ
          rw [basisTkl_comm β D h y r₂] at h2; simp only [basisOverlapFactor_tk]
          linear_combination basisTkl β D h (e k₀) y g σ * Ψ σ * (h1 - h2),
        quenchedExpect_sub, quenchedExpect_sub,
        quenchedExpect_tkl_mul_eq_zero β D h g (he1 k₀) _ fun σ τ hst ↦ by
          simp only [basisTkl_def, basisTk_def, hst _ (he1 k), hst _ hr.symm, hΨ1 σ τ hst],
        quenchedExpect_tkl_mul_tkl_eq_zero β D h g (he2 k₀).symm hr.symm Ψ hΨ2, sub_zero, zero_sub]
    · simp only [hr.symm, ↓reduceIte]
      rw [show (fun σ ↦ basisTkl β D h (e k₀) y g σ * basisOverlapFactor p q e (.tk k) r₁ y σ *
          Ψ σ) = fun σ ↦ basisTkl β D h (e k₀) y g σ * basisTkl β D h (e k) y g σ * Ψ σ +
          basisTkl β D h (e k₀) y g σ * ((basisTk β D h (e k) g σ - basisTk β D h r₁ g σ) * Ψ σ) -
          basisTkl β D h (e k₀) y g σ * basisTkl β D h r₁ y g σ * Ψ σ from funext fun σ ↦ by
          have h1 := overlap_sub_eq_basis (S := S) β D h q (e k) y g σ
          have h2 := overlap_sub_eq_basis (S := S) β D h q r₁ y g σ
          simp only [basisOverlapFactor_tk]
          linear_combination basisTkl β D h (e k₀) y g σ * Ψ σ * (h1 - h2),
        quenchedExpect_sub, quenchedExpect_add,
        quenchedExpect_tkl_mul_eq_zero β D h g (he2 k₀) _ fun σ τ hst ↦ by
          simp only [basisTk_def, hst _ (he2 k), hst _ hr, hΨ2 σ τ hst],
        quenchedExpect_tkl_mul_tkl_eq_zero β D h g (he1 k₀).symm hr Ψ hΨ1, add_zero, sub_zero]
  | t =>
    rcases hy with rfl | rfl
    · rw [show (fun σ ↦ basisTkl β D h (e k₀) y g σ * basisOverlapFactor p q e .t y r₂ σ *
          Ψ σ) = fun σ ↦ basisTkl β D h (e k₀) y g σ * basisTk β D h y g σ * Ψ σ +
          basisTkl β D h (e k₀) y g σ *
            ((basisTk β D h r₂ g σ + basisTGen (S := S) β D h q g) * Ψ σ) +
          basisTkl β D h (e k₀) y g σ * basisTkl β D h r₂ y g σ * Ψ σ from funext fun σ ↦ by
          have h1 := overlap_sub_eq_basis (S := S) β D h q y r₂ g σ
          rw [basisTkl_comm β D h y r₂] at h1; simp only [basisOverlapFactor_t]
          linear_combination basisTkl β D h (e k₀) y g σ * Ψ σ * h1,
        quenchedExpect_add, quenchedExpect_add,
        quenchedExpect_tkl_mul_eq_zero β D h g (he1 k₀) _ fun σ τ hst ↦ by
          simp only [basisTk_def, hst _ hr.symm, hΨ1 σ τ hst],
        quenchedExpect_tkl_mul_tkl_eq_zero β D h g (he2 k₀).symm hr.symm Ψ hΨ2, add_zero, add_zero]
    · rw [show (fun σ ↦ basisTkl β D h (e k₀) y g σ * basisOverlapFactor p q e .t r₁ y σ *
          Ψ σ) = fun σ ↦ basisTkl β D h (e k₀) y g σ * basisTk β D h y g σ * Ψ σ +
          basisTkl β D h (e k₀) y g σ *
            ((basisTk β D h r₁ g σ + basisTGen (S := S) β D h q g) * Ψ σ) +
          basisTkl β D h (e k₀) y g σ * basisTkl β D h r₁ y g σ * Ψ σ from funext fun σ ↦ by
          have h1 := overlap_sub_eq_basis (S := S) β D h q r₁ y g σ
          simp only [basisOverlapFactor_t]
          linear_combination basisTkl β D h (e k₀) y g σ * Ψ σ * h1,
        quenchedExpect_add, quenchedExpect_add,
        quenchedExpect_tkl_mul_eq_zero β D h g (he2 k₀) _ fun σ τ hst ↦ by
          simp only [basisTk_def, hst _ hr, hΨ2 σ τ hst],
        quenchedExpect_tkl_mul_tkl_eq_zero β D h g (he1 k₀).symm hr Ψ hΨ1, add_zero, add_zero]
  | sk k =>
    rcases hy with rfl | rfl
    · simp only [↓reduceIte]
      rw [show (fun σ ↦ basisTkl β D h (e k₀) y g σ * basisOverlapFactor p q e (.sk k) y r₂ σ *
          Ψ σ) = fun σ ↦ basisTkl β D h (e k₀) y g σ * (basisSl β D h (e k) g σ * Ψ σ) -
          basisTkl β D h (e k₀) y g σ * basisSl β D h y g σ * Ψ σ from funext fun σ ↦ by
          have h1 := selfOverlap_sub_eq_basis (S := S) β D h p (e k) g σ
          have h2 := selfOverlap_sub_eq_basis (S := S) β D h p y g σ
          simp only [basisOverlapFactor_sk]
          linear_combination basisTkl β D h (e k₀) y g σ * Ψ σ * (h1 - h2),
        quenchedExpect_sub,
        quenchedExpect_tkl_mul_eq_zero β D h g (he1 k₀) _ fun σ τ hst ↦ by
          simp only [basisSl_def, hst _ (he1 k), hΨ1 σ τ hst], zero_sub]
    · simp only [hr.symm, ↓reduceIte]; simp_rw [mul_assoc]
      exact quenchedExpect_tkl_mul_eq_zero β D h g (he2 k₀) _ fun σ τ hst ↦ by
        simp only [basisOverlapFactor_sk, overlap_def, hst _ hr, hst _ (he2 k), hΨ2 σ τ hst]
  | s =>
    rcases hy with rfl | rfl
    · simp only [↓reduceIte]
      rw [show (fun σ ↦ basisTkl β D h (e k₀) y g σ * basisOverlapFactor p q e .s y r₂ σ *
          Ψ σ) = fun σ ↦ basisTkl β D h (e k₀) y g σ * basisSl β D h y g σ * Ψ σ +
          basisTkl β D h (e k₀) y g σ * (basisSGen (S := S) β D h p g * Ψ σ) from funext fun σ ↦ by
          have h1 := selfOverlap_sub_eq_basis (S := S) β D h p y g σ
          simp only [basisOverlapFactor_s]
          linear_combination basisTkl β D h (e k₀) y g σ * Ψ σ * h1,
        quenchedExpect_add,
        quenchedExpect_tkl_mul_eq_zero β D h g (he1 k₀) _ fun σ τ hst ↦ by simp only [hΨ1 σ τ hst],
        add_zero]
    · simp only [hr.symm, ↓reduceIte]; simp_rw [mul_assoc]
      exact quenchedExpect_tkl_mul_eq_zero β D h g (he2 k₀) _ fun σ τ hst ↦ by
        simp only [basisOverlapFactor_s, overlap_def, hst _ hr, hΨ2 σ τ hst]

lemma peel_tkl_mul_snoc_isOrderNO {S n : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S)
    (factors : List (BasisIdx n)) (s : Finset (Fin factors.length))
    {v₀ u : Fin factors.length} (hv₀ : v₀ ∈ s) (hu : u ∈ s.erase v₀)
    (k₀ : Fin n) {y : Fin (n + 2 * factors.length)}
    (hy_range : y ∉ Set.range (freshEmb n factors.length)) (extra : BasisIdx (n + 1)) :
    let e := freshEmb n factors.length; let ePlus := snocEmb e hy_range
    let pair₀ : {p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2} :=
      ⟨(k₀.castSucc, Fin.last n), Fin.castSucc_lt_last k₀⟩
    isOrderNO ((s.card : ℝ) + 1) (fun N ↦
      if 1 ≤ N then
        let p := fixedPointP S β D h; let q := fixedPointQ S β D h
        nuDisorderReplica (N := N) (S := S) β D h (fun g σ ↦
            basisTkl β D h (e k₀) y g σ * basisEvalGen β D h p q extra g (σ ∘ ePlus) *
              evalProd β D h factors ((s.erase v₀).erase u) g (σ ∘ e)) -
          (if extra = .tkl pair₀ then
            scaledVarA2 N S β D h *
              nuDisorderReplica (N := N) (S := S) β D h
                (evalProd β D h factors ((s.erase v₀).erase u))
          else 0)
      else 0) := by
  classical
  dsimp only; let p := fixedPointP S β D h; let q := fixedPointQ S β D h
  let e := freshEmb n factors.length; let ePlus := snocEmb e hy_range
  let pair₀ : {p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2} :=
    ⟨(k₀.castSucc, Fin.last n), Fin.castSucc_lt_last k₀⟩
  let s₂ := (s.erase v₀).erase u
  let m : BasisIdx (n + 1) → ℕ := fun idx ↦
    (if idx = .tkl pair₀ then 1 else 0) + (if idx = extra then 1 else 0) +
      (s₂.filter fun v ↦ mapCastBasis (factors.get v) = idx).card
  have hflt : (s₂.filter fun v ↦ mapCastBasis (factors.get v) = .tkl pair₀).card = 0 := by
    rw [Finset.filter_eq_empty_iff.mpr fun v _ ↦ mapCastBasis_ne_tkl (factors.get v) k₀,
      Finset.card_empty]
  have hs_pos := Finset.card_pos.mpr ⟨v₀, hv₀⟩
  have hs'_pos := Finset.card_pos.mpr ⟨u, hu⟩
  have hm_sum : (∑ idx : BasisIdx (n + 1), m idx) = s.card := by
    have h3 : (∑ idx : BasisIdx (n + 1),
        (s₂.filter fun v ↦ mapCastBasis (factors.get v) = idx).card) = s₂.card :=
      (Finset.card_eq_sum_card_fiberwise (s := s₂) (t := Finset.univ)
        (f := fun v ↦ mapCastBasis (factors.get v)) (fun _ _ ↦ Finset.mem_univ _)).symm
    simp only [m, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, h3]
    have h1 := Finset.card_erase_of_mem hv₀; have h2 := Finset.card_erase_of_mem hu
    dsimp only [s₂]; omega
  have hpeel := peel_one_tkl_pair (S := S) (n := n + 1) D h hβ0 hβ m pair₀
  rw [hm_sum] at hpeel
  refine (isOrderNO_congr fun N hN ↦ ?_).mp hpeel
  simp only [hN, ↓reduceIte]
  have hL : nuDisorderReplica (N := N) (S := S) β D h (basisProdEval β D h p q m) =
      nuDisorderReplica (N := N) (S := S) β D h (fun g σ ↦
        basisTkl β D h (e k₀) y g σ * basisEvalGen β D h p q extra g (σ ∘ ePlus) *
          evalProd β D h factors s₂ g (σ ∘ e)) := by
    rw [nuDisorderReplica_def, nuDisorderReplica_def]
    refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
    have hfn : (fun σ : Fin (n + 2 * factors.length) → Config N S ↦
          basisTkl β D h (e k₀) y g σ * basisEvalGen β D h p q extra g (σ ∘ ePlus) *
          evalProd β D h factors s₂ g (σ ∘ e)) =
        fun σ ↦ basisProdEval β D h p q m g (σ ∘ ePlus) := by
      ext σ
      have htkl : basisTkl β D h (e k₀) y g σ =
          basisEvalGen β D h p q (.tkl pair₀) g (σ ∘ ePlus) := by
        simp [basisTkl_def, basisEvalGen_tkl, ePlus, pair₀]
      have hprod : evalProd β D h factors s₂ g (σ ∘ e) =
          ∏ v ∈ s₂, basisEvalGen β D h p q (mapCastBasis (factors.get v)) g (σ ∘ ePlus) :=
        Finset.prod_congr rfl fun v _ ↦ (basisEvalGen_mapCastBasis β D h p q e hy_range _ g σ).symm
      rw [basisProdEval_def, htkl, hprod, prod_fiber_eq s₂ (fun v ↦ mapCastBasis (factors.get v))
        (fun idx ↦ basisEvalGen β D h p q idx g (σ ∘ ePlus))]
      simp only [m, pow_add, Finset.prod_mul_distrib, pow_ite, pow_one, pow_zero,
        Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte, mul_assoc]
    dsimp only; rw [hfn, quenchedExpect_reindex β D h g ePlus]
  rw [hL]
  by_cases hex : extra = .tkl pair₀
  · have hm_nat : m (.tkl pair₀) = 2 := by dsimp only [m]; rw [hflt, hex]; simp
    have hva2 : 0 ≤ scaledVarA2 N S β D h := by
      rw [scaledVarA2_def, varA2_def, show 1 - β ^ 2 * constA S β D h = constM3 S β D h by
        rw [constM3_def, ← constA_eq_constF_sub_constG]]
      exact div_nonneg (div_nonneg (constA_nonneg S β D h) (constM3_pos S D h hβ0 hβ).le)
        (Nat.cast_nonneg N)
    have hR : nuDisorderReplica (N := N) (S := S) β D h
          (basisProdEval β D h p q (Function.update m (.tkl pair₀) 0)) =
        nuDisorderReplica (N := N) (S := S) β D h (evalProd β D h factors s₂) := by
      rw [nuDisorderReplica_def, nuDisorderReplica_def]
      refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
      have hfn : (fun τ : Fin (n + 1) → Config N S ↦
            evalProd β D h factors s₂ g (τ ∘ Fin.castSuccEmb (n := n))) =
          fun τ ↦ basisProdEval β D h p q (Function.update m (.tkl pair₀) 0) g τ := by
        ext τ; dsimp only [evalProd]
        have hprod : (∏ v ∈ s₂, basisEvalGen β D h p q (factors.get v) g
              (τ ∘ Fin.castSuccEmb (n := n))) =
            ∏ v ∈ s₂, basisEvalGen β D h p q (mapCastBasis (factors.get v)) g τ :=
          Finset.prod_congr rfl fun v _ ↦ by
            cases factors.get v <;> simp [mapCastBasis, basisTkl_def, basisTk_def,
              basisSl_def, basisTGen_def, basisSGen_def]
        rw [basisProdEval_def, hprod, prod_fiber_eq s₂ (fun v ↦ mapCastBasis (factors.get v))
          (fun idx ↦ basisEvalGen β D h p q idx g τ)]
        refine Finset.prod_congr rfl fun idx _ ↦ ?_
        by_cases hidx : idx = .tkl pair₀
        · subst hidx; rw [Function.update_self, hflt]
        · simp [m, hidx, hex]
      have hre := quenchedExpect_reindex (S := S) β D h g (Fin.castSuccEmb (n := n))
        (evalProd (S := S) β D h factors s₂ g)
      exact (congrArg (quenchedExpect β D h g) hfn).symm.trans hre
    rw [ite_eq_left_iff.mpr (fun h0 ↦ absurd hex h0), hm_nat, show ((2 : ℕ) : ℤ) = 2 from rfl,
      stdGaussianMoment_two, one_mul, Real.sq_sqrt hva2, hR]
  · have hm_nat : m (.tkl pair₀) = 1 := by dsimp only [m]; rw [hflt]; simp [Ne.symm hex]
    rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hex), hm_nat, Nat.cast_one, stdGaussianMoment_one,
      zero_mul, zero_mul, sub_zero]

lemma basisOverlapFactorMinus_comp {N S n M K : ℕ} (hN : 1 ≤ N) (p q : ℝ)
    (e : Fin n ↪ Fin M) (f : Fin M ↪ Fin K) (idx : BasisIdx n) (r₁ r₂ : Fin M)
    (σ : Fin K → Config N S) :
    basisOverlapFactorMinus hN p q (e.trans f) idx (f r₁) (f r₂) σ =
      basisOverlapFactorMinus hN p q e idx r₁ r₂ (σ ∘ f) := by
  cases idx <;> simp only [basisOverlapFactorMinus_tkl, basisOverlapFactorMinus_tk,
    basisOverlapFactorMinus_t, basisOverlapFactorMinus_sk, basisOverlapFactorMinus_s,
    overlapMinus_def, overlap_def, lastSpinProd_def, lastSpin_def] <;> rfl

lemma basisOverlapFactor_comp {N S n M K : ℕ} (p q : ℝ)
    (e : Fin n ↪ Fin M) (f : Fin M ↪ Fin K) (idx : BasisIdx n) (r₁ r₂ : Fin M)
    (σ : Fin K → Config N S) :
    basisOverlapFactor p q (e.trans f) idx (f r₁) (f r₂) σ =
      basisOverlapFactor p q e idx r₁ r₂ (σ ∘ f) := by
  cases idx <;> simp only [basisOverlapFactor_tkl, basisOverlapFactor_tk,
    basisOverlapFactor_t, basisOverlapFactor_sk, basisOverlapFactor_s, overlap_def] <;> rfl

lemma nu0_overlapMinus_sub_q_mul_G0_cor {S n : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S)
    (factors : List (BasisIdx n)) (s : Finset (Fin factors.length))
    {v₀ : Fin factors.length} (hv₀ : v₀ ∈ s)
    {a b : Fin (2 * (n + 2 * factors.length))} (hab : a ≠ b) :
    let L := factors.length; let M := n + 2 * L
    isOrderNO ((s.card : ℝ) + 1) (fun N ↦
      if hN : 1 ≤ N then
        nu0 (N := N) (S := S) hN β D h (fun σ : Fin (2 * M) → Config N S ↦
            (overlapMinus hN a b σ - fixedPointQ S β D h) *
              ovMinusProd hN β D h factors (s.erase v₀) (σ ∘ eM2' M)) -
          nu (N := N) (S := S) β D h (fun σ : Fin (2 * M) → Config N S ↦
            (overlap a b σ - fixedPointQ S β D h) *
              ovProd β D h factors (s.erase v₀) (σ ∘ eM2' M))
      else 0) := by
  dsimp only; let L := factors.length; let M := n + 2 * L
  let e := freshEmb n L; let r₁ := freshR1 n L; let r₂ := freshR2 n L; let eM2 := eM2' M
  have hc := cor_last_spin_overlap_basis_mixed (S := S) (n := n) (m := 2 * M) D h hβ0 hβ
    (s.erase v₀) (∅ : Finset (Fin L)) (fun _ ↦ e.trans eM2) (fun v ↦ factors.get v)
    (fun v ↦ eM2 (r₁ v)) (fun v ↦ eM2 (r₂ v))
    (fun v _ ↦ eM2.injective.ne (freshR1_ne_freshR2 v v))
    (fun v _ ⟨k, hk⟩ ↦ freshR1_not_range' v ⟨k, eM2.injective hk⟩)
    (fun v _ ⟨k, hk⟩ ↦ freshR2_not_range' v ⟨k, eM2.injective hk⟩)
    (fun _ ↦ e.trans eM2) (fun v ↦ factors.get v) (fun v ↦ eM2 (r₁ v)) (fun v ↦ eM2 (r₂ v))
    (fun _ hx ↦ False.elim (Finset.notMem_empty _ hx))
    (fun _ hx ↦ False.elim (Finset.notMem_empty _ hx))
    (fun _ hx ↦ False.elim (Finset.notMem_empty _ hx))
    [(a, b)] [] (fun _ _ ↦ 1) 1 (fun _ _ _ ↦ by norm_num)
  have hs_pos : 1 ≤ s.card := Finset.card_pos.mpr ⟨v₀, hv₀⟩
  have hcard : (([(a, b)].length + ([] : List (Fin (2 * M) × Fin (2 * M))).length +
      (s.erase v₀).card + (∅ : Finset (Fin L)).card : ℕ) + 1 : ℝ) = (s.card : ℝ) + 1 := by
    rw [Finset.card_erase_of_mem hv₀]; simp only [List.length_singleton, List.length_nil,
      Finset.card_empty, add_zero, Nat.cast_add, Nat.cast_one, Nat.cast_sub hs_pos]; ring
  rw [hcard] at hc
  refine (isOrderNO_congr fun N hN ↦ ?_).mp hc
  simp only [hN, ↓reduceDIte, List.length_singleton, Fin.prod_univ_one, List.length_nil,
    Fin.prod_univ_zero, Finset.prod_empty, one_mul, mul_one]
  rw [show ([(a, b)] : List _).get 0 = (a, b) from rfl, targetOverlap_of_ne S β D h hab]
  dsimp only [ovMinusProd, ovProd, L, M, e, r₁, r₂, eM2]
  simp_rw [basisOverlapFactorMinus_comp, basisOverlapFactor_comp]

lemma tklDiff_to_nu_basisTkl {S n : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S)
    (factors : List (BasisIdx n)) (s : Finset (Fin factors.length))
    {v₀ : Fin factors.length} (hv₀ : v₀ ∈ s) (k₀ : Fin n)
    {y : Fin (n + 2 * factors.length)}
    (hy1 : y ≠ freshEmb n factors.length k₀) (hy2 : y ≠ freshR1 n factors.length v₀) :
    let L := factors.length; let M := n + 2 * L
    let e := freshEmb n L; let eM2 := eM2' M; let shiftM := shiftM' M
    let q := fixedPointQ S β D h
    isOrderNO ((s.card : ℝ) + 1) (fun N ↦
      if hN : 1 ≤ N then
        nu0 (N := N) (S := S) hN β D h (fun σ : Fin (2 * M) → Config N S ↦
            ((overlapMinus hN (eM2 (e k₀)) (eM2 y) σ - q) -
              (overlapMinus hN (eM2 (freshR1 n L v₀)) (eM2 y) σ - q) -
              (overlapMinus hN (eM2 (e k₀)) (shiftM y) σ - q) +
              (overlapMinus hN (eM2 (freshR1 n L v₀)) (shiftM y) σ - q)) *
              ovMinusProd hN β D h factors (s.erase v₀) (σ ∘ eM2)) -
          nuDisorderReplica (N := N) (S := S) β D h (fun g (σ : Fin M → Config N S) ↦
            basisTkl β D h (e k₀) y g σ * ovProd β D h factors (s.erase v₀) σ)
      else 0) := by
  let L := factors.length; let M := n + 2 * L
  let e := freshEmb n L; let r₁ := freshR1 n L; let eM2 := eM2' M; let shiftM := shiftM' M
  let q := fixedPointQ S β D h
  have hcor := fun {a b} hab ↦ nu0_overlapMinus_sub_q_mul_G0_cor D h hβ0 hβ factors s hv₀
    (a := a) (b := b) hab
  have hsum := isOrderNO_add (isOrderNO_sub (isOrderNO_sub
    (hcor (eM2.injective.ne hy1.symm)) (hcor (eM2.injective.ne hy2.symm)))
    (hcor (eM2'_ne_shiftM' (e k₀) y))) (hcor (eM2'_ne_shiftM' (r₁ v₀) y))
  refine (isOrderNO_congr fun N hN ↦ ?_).mp hsum
  simp only [hN, ↓reduceDIte]
  let Gm : (Fin (2 * M) → Config N S) → ℝ :=
    fun σ ↦ ovMinusProd hN β D h factors (s.erase v₀) (σ ∘ eM2)
  let Gf : (Fin (2 * M) → Config N S) → ℝ :=
    fun σ ↦ ovProd β D h factors (s.erase v₀) (σ ∘ eM2)
  have hnu0_eq : nu0 (N := N) (S := S) hN β D h (fun σ ↦
        ((overlapMinus hN (eM2 (e k₀)) (eM2 y) σ - q) -
          (overlapMinus hN (eM2 (r₁ v₀)) (eM2 y) σ - q) -
          (overlapMinus hN (eM2 (e k₀)) (shiftM y) σ - q) +
          (overlapMinus hN (eM2 (r₁ v₀)) (shiftM y) σ - q)) * Gm σ) =
      nu0 hN β D h (fun σ ↦ (overlapMinus hN (eM2 (e k₀)) (eM2 y) σ - q) * Gm σ) -
        nu0 hN β D h (fun σ ↦ (overlapMinus hN (eM2 (r₁ v₀)) (eM2 y) σ - q) * Gm σ) -
        nu0 hN β D h (fun σ ↦ (overlapMinus hN (eM2 (e k₀)) (shiftM y) σ - q) * Gm σ) +
        nu0 hN β D h (fun σ ↦ (overlapMinus hN (eM2 (r₁ v₀)) (shiftM y) σ - q) * Gm σ) := by
    rw [← nu0_sub, ← nu0_sub, ← nu0_add]; congr 1; ext σ; ring
  have hnu_eq : nu (N := N) (S := S) β D h
        (fun σ ↦ (overlap (eM2 (e k₀)) (eM2 y) σ - q) * Gf σ) -
      nu β D h (fun σ ↦ (overlap (eM2 (r₁ v₀)) (eM2 y) σ - q) * Gf σ) -
      nu β D h (fun σ ↦ (overlap (eM2 (e k₀)) (shiftM y) σ - q) * Gf σ) +
      nu β D h (fun σ ↦ (overlap (eM2 (r₁ v₀)) (shiftM y) σ - q) * Gf σ) =
      nuDisorderReplica (N := N) (S := S) β D h (fun g (σ : Fin M → Config N S) ↦
        basisTkl β D h (e k₀) y g σ * ovProd β D h factors (s.erase v₀) σ) := by
    rw [← nu_sub, ← nu_sub, ← nu_add, show (fun σ ↦ (overlap (eM2 (e k₀)) (eM2 y) σ - q) * Gf σ -
        (overlap (eM2 (r₁ v₀)) (eM2 y) σ - q) * Gf σ -
        (overlap (eM2 (e k₀)) (shiftM y) σ - q) * Gf σ +
        (overlap (eM2 (r₁ v₀)) (shiftM y) σ - q) * Gf σ) = fun σ ↦
        (overlap (eM2 (e k₀)) (eM2 y) σ - overlap (eM2 (e k₀)) (shiftM y) σ -
          overlap (eM2 (r₁ v₀)) (eM2 y) σ + overlap (eM2 (r₁ v₀)) (shiftM y) σ) * Gf σ from
      funext fun _ ↦ by ring, nu_def, nuDisorderReplica_def]
    refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
    have hind := ovProd_comp_eM2_indep (N := N) (S := S) β D h factors (s.erase v₀)
      (Finset.notMem_erase v₀ s) y
    have hq := quenchedExpect_overlap_Tkl_mul (N := N) (S := S) β D h g
      (eM2'_ne_shiftM' (r₁ v₀) y) (eM2'_ne_shiftM' (e k₀) y) (eM2.injective.ne hy2) Gf
      hind.1 hind.2
    let H : (Fin M → Config N S) → ℝ :=
      fun τ ↦ basisTkl β D h (e k₀) y g τ * ovProd β D h factors (s.erase v₀) τ
    have hcomp : (fun σ ↦ basisTkl β D h (eM2 (e k₀)) (eM2 y) g σ * Gf σ) =
        fun σ ↦ H (σ ∘ eM2) := by
      ext σ; simp [H, basisTkl_def, Gf]
    dsimp only; rw [hq, hcomp]; exact quenchedExpect_reindex β D h g eM2 H
  dsimp only [Gm, Gf, L, M, r₁, q] at hnu0_eq hnu_eq; rw [hnu0_eq, ← hnu_eq]; ring

private noncomputable def tklDiffPairTail {S n : ℕ} (β D h : ℝ)
    (factors : List (BasisIdx n)) (s : Finset (Fin factors.length))
    (v₀ : Fin factors.length) (k₀ : Fin n) (y : Fin (n + 2 * factors.length)) (N : ℕ) : ℝ :=
  if 1 ≤ N then
    nuDisorderReplica (N := N) (S := S) β D h
        (fun g (σ : Fin (n + 2 * factors.length) → Config N S) ↦
          basisTkl β D h (freshEmb n factors.length k₀) y g σ *
            ovProd β D h factors (s.erase v₀) σ) -
      ∑ u ∈ (s.erase v₀).filter (fun u ↦ factors.get u = .tk k₀ ∧ y = freshR2 n factors.length u),
        scaledVarA2 N S β D h *
          nuDisorderReplica (N := N) (S := S) β D h (evalProd β D h factors ((s.erase v₀).erase u))
  else 0

private lemma tklDiffTail_emb_isOrderNO {S n : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S)
    (factors : List (BasisIdx n)) (s : Finset (Fin factors.length))
    {v₀ : Fin factors.length} (hv₀ : v₀ ∈ s) (k₀ : Fin n)
    (hno_tkl : ∀ v ∈ s.erase v₀, ∀ pair, factors.get v ≠ .tkl pair)
    {y : Fin (n + 2 * factors.length)} (hy1 : y ≠ freshEmb n factors.length k₀)
    {k : Fin n} (hky_eq : freshEmb n factors.length k = y) :
    isOrderNO ((s.card : ℝ) + 1) (tklDiffPairTail (S := S) β D h factors s v₀ k₀ y) := by
  classical
  let e := freshEmb n factors.length; let r₂ := freshR2 n factors.length
  let p := fixedPointP S β D h; let q := fixedPointQ S β D h
  have hkk₀ : k ≠ k₀ := fun h0 ↦ hy1 (by rw [← hky_eq, h0])
  have hflt : (s.erase v₀).filter (fun u ↦ factors.get u = .tk k₀ ∧ y = r₂ u) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun u _ ⟨_, hyu⟩ ↦ freshR2_not_range' u ⟨k, hky_eq.trans hyu⟩
  let pair₀ : {p : Fin n × Fin n // p.1 < p.2} :=
    if hlt : k₀ < k then ⟨(k₀, k), hlt⟩ else ⟨(k, k₀), lt_of_le_of_ne (le_of_not_gt hlt) hkk₀⟩
  let m : BasisIdx n → ℕ := fun idx ↦
    (if idx = .tkl pair₀ then 1 else 0) + ((s.erase v₀).filter fun v ↦ factors.get v = idx).card
  have h0_tkl : (s.erase v₀).filter (fun v ↦ factors.get v = .tkl pair₀) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun v hv ↦ hno_tkl v hv pair₀
  have hm_pair : m (.tkl pair₀) = 1 := by dsimp only [m]; rw [h0_tkl]; simp
  have hs_pos := Finset.card_pos.mpr ⟨v₀, hv₀⟩
  have hm_sum : (∑ idx : BasisIdx n, m idx) = s.card := by
    have h3 : (∑ idx : BasisIdx n,
        ((s.erase v₀).filter fun v ↦ factors.get v = idx).card) = (s.erase v₀).card :=
      (Finset.card_eq_sum_card_fiberwise (s := s.erase v₀) (t := Finset.univ)
        (f := fun v ↦ factors.get v) (fun _ _ ↦ Finset.mem_univ _)).symm
    simp only [m, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, h3,
      Finset.card_erase_of_mem hv₀]; omega
  have hpeel := peel_one_tkl_pair (S := S) (n := n) D h hβ0 hβ m pair₀
  rw [hm_sum] at hpeel
  refine (isOrderNO_congr fun N hN ↦ ?_).mp hpeel
  simp only [tklDiffPairTail, hN, ↓reduceIte, hm_pair, Nat.cast_one, stdGaussianMoment_one,
    zero_mul, sub_zero, nuDisorderReplica_def]
  rw [show (s.erase v₀).filter (fun u ↦ factors.get u = .tk k₀ ∧ y = r₂ u) = ∅ from hflt,
    Finset.sum_empty, sub_zero]
  refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
  have hindep : ∀ v ∈ s.erase v₀,
      ∀ r ∈ ({freshR1 n factors.length v, r₂ v} : Set (Fin (n + 2 * factors.length))),
      ∀ σ τ : Fin (n + 2 * factors.length) → Config N S, (∀ j ≠ r, σ j = τ j) →
        basisTkl β D h (e k₀) y g σ = basisTkl β D h (e k₀) y g τ := fun v _ r hr σ τ hst ↦ by
    rw [← hky_eq]; dsimp only [e]
    rw [basisTkl_def, basisTkl_def, hst _ ((fresh_mem_indep hr).1 k₀),
      hst _ ((fresh_mem_indep hr).1 k)]
  dsimp only [ovProd]
  rw [quenchedExpect_extra_prod_basisOverlapFactor β D h p q g factors (s.erase v₀) _ hindep]
  have hcomp : (fun σ : Fin (n + 2 * factors.length) → Config N S ↦
        basisTkl β D h (e k₀) y g σ *
          ∏ v ∈ s.erase v₀, basisEvalGen β D h p q (factors.get v) g (σ ∘ e)) =
      fun σ ↦ basisProdEval β D h p q m g (σ ∘ e) := by
    ext σ
    have htkl : basisTkl β D h (e k₀) y g σ = basisEvalGen β D h p q (.tkl pair₀) g (σ ∘ e) := by
      rw [← hky_eq]; dsimp only [pair₀]; split_ifs
      · simp only [basisEvalGen_tkl, basisTkl_def, Function.comp_apply, e]
      · rw [basisTkl_comm]; simp only [basisEvalGen_tkl, basisTkl_def, Function.comp_apply, e]
    rw [basisProdEval_def, htkl, prod_fiber_eq (s.erase v₀) (fun v ↦ factors.get v)
      (fun idx ↦ basisEvalGen β D h p q idx g (σ ∘ e))]
    simp only [m, pow_add, Finset.prod_mul_distrib, pow_ite, pow_one, pow_zero, Finset.prod_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  change quenchedExpect β D h g (basisProdEval β D h p q m g) = _
  rw [hcomp, quenchedExpect_reindex β D h g e (basisProdEval β D h p q m g)]

private lemma tklDiffTail_fresh_isOrderNO {S n : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S)
    (factors : List (BasisIdx n)) (s : Finset (Fin factors.length))
    {v₀ u : Fin factors.length} (hv₀ : v₀ ∈ s) (hu : u ∈ s.erase v₀) (k₀ : Fin n)
    (hno_tkl : ∀ v ∈ s.erase v₀, ∀ pair, factors.get v ≠ .tkl pair)
    {y : Fin (n + 2 * factors.length)} (hy_e : y ∉ Set.range (freshEmb n factors.length))
    (huy : y = freshR1 n factors.length u ∨ y = freshR2 n factors.length u) :
    isOrderNO ((s.card : ℝ) + 1) (tklDiffPairTail (S := S) β D h factors s v₀ k₀ y) := by
  classical
  let e := freshEmb n factors.length; let r₁ := freshR1 n factors.length
  let r₂ := freshR2 n factors.length; let p := fixedPointP S β D h; let q := fixedPointQ S β D h
  have hy_w : ∀ w ≠ u, ∀ r ∈ ({r₁ w, r₂ w} : Set (Fin (n + 2 * factors.length))), y ≠ r :=
    fun w hw r hr h0 ↦ by
      rcases huy with rfl | rfl <;> rcases hr with rfl | rfl
      exacts [hw (freshR1_inj h0).symm, freshR1_ne_freshR2 u w h0,
        freshR1_ne_freshR2 w u h0.symm, hw (freshR2_inj h0).symm]
  have hrest : ∀ (N : ℕ) (g : Disorder N), ∀ w ∈ (s.erase v₀).erase u,
      ∀ r ∈ ({r₁ w, r₂ w} : Set (Fin (n + 2 * factors.length))),
        ∀ σ τ : Fin (n + 2 * factors.length) → Config N S, (∀ j ≠ r, σ j = τ j) →
          basisTkl β D h (e k₀) y g σ *
              basisOverlapFactor p q e (factors.get u) (r₁ u) (r₂ u) σ =
            basisTkl β D h (e k₀) y g τ *
              basisOverlapFactor p q e (factors.get u) (r₁ u) (r₂ u) τ :=
    fun N g w hw r hr σ τ hst ↦ by
      have hne := Finset.ne_of_mem_erase hw
      congr 1
      · dsimp only [e]
        rw [basisTkl_def, basisTkl_def, hst _ ((fresh_mem_indep hr).1 k₀),
          hst _ (hy_w w hne r hr)]
      · exact basisOverlapFactor_eq_of_comp p q e (factors.get u) σ τ
          (hst _ ((fresh_mem_indep hr).2 u hne.symm).1)
          (hst _ ((fresh_mem_indep hr).2 u hne.symm).2)
          fun j ↦ hst _ ((fresh_mem_indep hr).1 j)
  let Ψ : ∀ N : ℕ, Disorder N → (Fin (n + 2 * factors.length) → Config N S) → ℝ := fun N g σ ↦
    evalProd β D h factors ((s.erase v₀).erase u) g (σ ∘ e)
  have hΨ_indep : ∀ (N : ℕ) (g : Disorder N),
      ∀ r ∈ ({r₁ u, r₂ u} : Set (Fin (n + 2 * factors.length))),
      ∀ σ τ, (∀ j ≠ r, σ j = τ j) → Ψ N g σ = Ψ N g τ := fun N g r hr σ τ hst ↦ by
    dsimp only [Ψ]; rw [show σ ∘ e = τ ∘ e from funext fun j ↦ hst (e j) ((fresh_mem_indep hr).1 j)]
  let ePlus := snocEmb e hy_e
  let pair₀ : {p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2} :=
    ⟨(k₀.castSucc, Fin.last n), Fin.castSucc_lt_last k₀⟩
  have hzero_r1 : y = r₁ u →
      (s.erase v₀).filter (fun w ↦ factors.get w = .tk k₀ ∧ y = r₂ w) = ∅ := fun hyu ↦
    Finset.filter_eq_empty_iff.mpr fun w _ ⟨_, hyw⟩ ↦ freshR1_ne_freshR2 u w (hyu.symm.trans hyw)
  have hzero_r2 : y = r₂ u → factors.get u ≠ .tk k₀ →
      (s.erase v₀).filter (fun w ↦ factors.get w = .tk k₀ ∧ y = r₂ w) = ∅ := fun hyu hne ↦
    Finset.filter_eq_empty_iff.mpr fun w _ ⟨hw_tk, hyw⟩ ↦
      hne (by rw [freshR2_inj (hyu.symm.trans hyw), hw_tk])
  have hsplit_q : ∀ (N : ℕ) (g : Disorder N), quenchedExpect β D h g (fun σ ↦
        basisTkl β D h (e k₀) y g σ * ovProd β D h factors (s.erase v₀) σ) =
      quenchedExpect β D h g (fun σ ↦
        basisTkl β D h (e k₀) y g σ *
          basisOverlapFactor p q e (factors.get u) (r₁ u) (r₂ u) σ * Ψ N g σ) := fun N g ↦ by
    rw [show (fun σ ↦ basisTkl β D h (e k₀) y g σ * ovProd β D h factors (s.erase v₀) σ) =
        fun σ ↦ (basisTkl β D h (e k₀) y g σ *
          basisOverlapFactor p q e (factors.get u) (r₁ u) (r₂ u) σ) *
          ovProd β D h factors ((s.erase v₀).erase u) σ from
      funext fun σ ↦ by dsimp only [ovProd]; rw [← Finset.mul_prod_erase (s.erase v₀) _ hu]; ring]
    exact quenchedExpect_extra_prod_basisOverlapFactor β D h p q g factors
      ((s.erase v₀).erase u) _ (hrest N g)
  have hkill_snoc : ∀ (sgn : ℝ) (extra : BasisIdx (n + 1)),
      (∀ (N : ℕ) (g : Disorder N), quenchedExpect β D h g (fun σ ↦
          basisTkl β D h (e k₀) y g σ *
            basisOverlapFactor p q e (factors.get u) (r₁ u) (r₂ u) σ * Ψ N g σ) =
        sgn * quenchedExpect β D h g (fun σ ↦
          basisTkl β D h (e k₀) y g σ * basisEvalGen β D h p q extra g (σ ∘ ePlus) * Ψ N g σ)) →
      extra ≠ .tkl pair₀ →
      (s.erase v₀).filter (fun w ↦ factors.get w = .tk k₀ ∧ y = r₂ w) = ∅ →
      isOrderNO ((s.card : ℝ) + 1) (tklDiffPairTail (S := S) β D h factors s v₀ k₀ y) :=
    fun sgn extra hqg hex_ne hflt0 ↦ by
      have hp := isOrderNO_const_mul sgn
        (peel_tkl_mul_snoc_isOrderNO D h hβ0 hβ factors s hv₀ hu k₀ hy_e extra)
      refine (isOrderNO_congr fun N hN ↦ ?_).mp hp
      dsimp only [tklDiffPairTail, pair₀] at hex_ne ⊢
      simp only [hN, ↓reduceIte, hex_ne, sub_zero, show (s.erase v₀).filter (fun w ↦
            factors.get w = .tk k₀ ∧ y = freshR2 n factors.length w) = ∅ from hflt0,
        Finset.sum_empty, nuDisorderReplica_def, ← integral_const_mul]
      exact (integral_congr_ae (Eventually.of_forall fun g ↦ (hsplit_q N g).trans (hqg N g))).symm
  have hkill_zero : (∀ (N : ℕ) (g : Disorder N), quenchedExpect β D h g (fun σ ↦
        basisTkl β D h (e k₀) y g σ *
          basisOverlapFactor p q e (factors.get u) (r₁ u) (r₂ u) σ * Ψ N g σ) = 0) →
      (s.erase v₀).filter (fun w ↦ factors.get w = .tk k₀ ∧ y = r₂ w) = ∅ →
      isOrderNO ((s.card : ℝ) + 1) (tklDiffPairTail (S := S) β D h factors s v₀ k₀ y) :=
    fun hq0 hflt0 ↦ by
      refine (isOrderNO_congr fun N hN ↦ ?_).mp (isOrderNO_zero ((s.card : ℝ) + 1))
      dsimp only [tklDiffPairTail]
      simp only [hN, ↓reduceIte, show (s.erase v₀).filter (fun w ↦
            factors.get w = .tk k₀ ∧ y = freshR2 n factors.length w) = ∅ from hflt0,
        Finset.sum_empty, sub_zero, nuDisorderReplica_def]
      exact (integral_eq_zero_of_ae (Eventually.of_forall fun g ↦
        (hsplit_q N g).trans (hq0 N g))).symm
  have hred := fun (N : ℕ) (g : Disorder N) ↦ quenchedExpect_tkl_mul_basisOverlapFactor β D h p q g
    e (k₀ := k₀) (freshR1_ne_freshR2 u u) (freshR1_not_range' u) (freshR2_not_range' u) huy
    (factors.get u) (hno_tkl u hu) (Ψ N g) (hΨ_indep N g _ (Set.mem_insert _ _))
    (hΨ_indep N g _ (Set.mem_insert_of_mem _ rfl))
  have htk_eq : ∀ (N : ℕ) (g : Disorder N) (σ : Fin (n + 2 * factors.length) → Config N S),
      basisTk β D h y g σ = basisEvalGen β D h p q (.tk (Fin.last n)) g (σ ∘ ePlus) :=
    fun _ _ _ ↦ by simp [basisEvalGen_tk, basisTk_def, ePlus]
  have hsk_eq : ∀ (N : ℕ) (g : Disorder N) (σ : Fin (n + 2 * factors.length) → Config N S),
      basisSl β D h y g σ = basisEvalGen β D h p q (.sk (Fin.last n)) g (σ ∘ ePlus) :=
    fun _ _ _ ↦ by simp [basisEvalGen_sk, basisSl_def, ePlus]
  cases hfu : factors.get u with
  | tkl pair => exact False.elim (hno_tkl u hu pair hfu)
  | tk k =>
    rcases huy with rfl | rfl
    · exact hkill_snoc (-1) (.tk (Fin.last n)) (fun N g ↦ by
        have hr := hred N g; dsimp only [r₁, r₂]; rw [hfu] at hr ⊢; simp only [↓reduceIte] at hr
        rw [hr, neg_eq_neg_one_mul]; exact congrArg ((-1) * ·)
          (congrArg (quenchedExpect β D h g) (funext fun σ ↦ by rw [htk_eq])))
        (by simp [pair₀]) (hzero_r1 rfl)
    · let extra := BasisIdx.tkl ⟨(k.castSucc, Fin.last n), Fin.castSucc_lt_last k⟩
      have hp := peel_tkl_mul_snoc_isOrderNO D h hβ0 hβ factors s hv₀ hu k₀ hy_e extra
      refine (isOrderNO_congr fun N hN ↦ ?_).mp hp
      dsimp only [tklDiffPairTail]; simp only [hN, ↓reduceIte]
      have hnu_eq : nuDisorderReplica (N := N) (S := S) β D h (fun g σ ↦
            basisTkl β D h (e k₀) (r₂ u) g σ * ovProd β D h factors (s.erase v₀) σ) =
          nuDisorderReplica (N := N) (S := S) β D h (fun g σ ↦
            basisTkl β D h (e k₀) (r₂ u) g σ *
              basisEvalGen β D h p q extra g (σ ∘ ePlus) * Ψ N g σ) := by
        rw [nuDisorderReplica_def, nuDisorderReplica_def]
        refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
        have hr := hred N g; simp only [hfu, (freshR1_ne_freshR2 u u).symm, ↓reduceIte] at hr
        have hs := hsplit_q N g; dsimp only [r₁, r₂] at hs; dsimp only [r₂]; rw [hs, hfu, hr]
        exact congrArg (quenchedExpect β D h g) (funext fun σ ↦ by
          simp [extra, basisEvalGen_tkl, basisTkl_def, ePlus])
      dsimp only [r₂, p, q, e, ePlus] at hnu_eq ⊢; rw [hnu_eq]
      by_cases hkk : k = k₀
      · subst hkk
        have hf1 : (s.erase v₀).filter (fun w ↦ factors.get w = .tk k ∧
            freshR2 n factors.length u = freshR2 n factors.length w) = {u} := by
          ext w; simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun ⟨_, _, hw⟩ ↦ (freshR2_inj hw).symm, by rintro rfl; exact ⟨hu, hfu, rfl⟩⟩
        dsimp only [extra, Ψ, e]; simp only [↓reduceIte, hf1, Finset.sum_singleton]
      · have hne_ex : extra ≠ .tkl pair₀ := fun h0 ↦ by
          simp only [extra, pair₀, BasisIdx.tkl.injEq, Subtype.mk.injEq, Prod.mk.injEq] at h0
          exact hkk (Fin.castSucc_injective _ h0.1)
        have hf0 : (s.erase v₀).filter (fun w ↦ factors.get w = .tk k₀ ∧
            freshR2 n factors.length u = freshR2 n factors.length w) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun w _ ⟨hw, hyw⟩ ↦
            hkk (BasisIdx.tk.inj (by rw [← hfu, ← hw, freshR2_inj hyw]))
        dsimp only [pair₀] at hne_ex; dsimp only [Ψ, e]
        rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hne_ex, hf0, Finset.sum_empty]
  | t =>
    exact hkill_snoc 1 (.tk (Fin.last n)) (fun N g ↦ by
      have hr := hred N g; dsimp only [r₁, r₂]; rw [hfu] at hr ⊢
      rw [hr, one_mul]; exact congrArg (quenchedExpect β D h g) (funext fun σ ↦ by rw [htk_eq]))
      (by simp [pair₀]) (by
        rcases huy with rfl | rfl
        · exact hzero_r1 rfl
        · exact hzero_r2 rfl (by rw [hfu]; simp))
  | sk k =>
    rcases huy with rfl | rfl
    · exact hkill_snoc (-1) (.sk (Fin.last n)) (fun N g ↦ by
        have hr := hred N g; dsimp only [r₁, r₂]; rw [hfu] at hr ⊢; simp only [↓reduceIte] at hr
        rw [hr, neg_eq_neg_one_mul]; exact congrArg ((-1) * ·)
          (congrArg (quenchedExpect β D h g) (funext fun σ ↦ by rw [hsk_eq])))
        (by simp [pair₀]) (hzero_r1 rfl)
    · exact hkill_zero (fun N g ↦ by
        have hr := hred N g; dsimp only [r₁, r₂]; rw [hfu] at hr ⊢
        simp only [(freshR1_ne_freshR2 u u).symm, ↓reduceIte] at hr; exact hr)
        (hzero_r2 rfl (by rw [hfu]; simp))
  | s =>
    rcases huy with rfl | rfl
    · exact hkill_snoc 1 (.sk (Fin.last n)) (fun N g ↦ by
        have hr := hred N g; dsimp only [r₁, r₂]; rw [hfu] at hr ⊢; simp only [↓reduceIte] at hr
        rw [hr, one_mul]; exact congrArg (quenchedExpect β D h g) (funext fun σ ↦ by rw [hsk_eq]))
        (by simp [pair₀]) (hzero_r1 rfl)
    · exact hkill_zero (fun N g ↦ by
        have hr := hred N g; dsimp only [r₁, r₂]; rw [hfu] at hr ⊢
        simp only [(freshR1_ne_freshR2 u u).symm, ↓reduceIte] at hr; exact hr)
        (hzero_r2 rfl (by rw [hfu]; simp))

lemma tklDiff_pair_isOrderNO {S n : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S)
    (factors : List (BasisIdx n)) (s : Finset (Fin factors.length))
    {v₀ : Fin factors.length} (hv₀ : v₀ ∈ s) (k₀ : Fin n)
    (hno_tkl : ∀ v ∈ s.erase v₀, ∀ pair, factors.get v ≠ .tkl pair)
    {y : Fin (n + 2 * factors.length)}
    (hy1 : y ≠ freshEmb n factors.length k₀) (hy2 : y ≠ freshR1 n factors.length v₀) :
    let L := factors.length; let M := n + 2 * L
    let e := freshEmb n L; let eM2 := eM2' M; let shiftM := shiftM' M
    let q := fixedPointQ S β D h
    isOrderNO ((s.card : ℝ) + 1) (fun N ↦
      if hN : 1 ≤ N then
        nu0 (N := N) (S := S) hN β D h (fun σ : Fin (2 * M) → Config N S ↦
            ((overlapMinus hN (eM2 (e k₀)) (eM2 y) σ - q) -
              (overlapMinus hN (eM2 (freshR1 n L v₀)) (eM2 y) σ - q) -
              (overlapMinus hN (eM2 (e k₀)) (shiftM y) σ - q) +
              (overlapMinus hN (eM2 (freshR1 n L v₀)) (shiftM y) σ - q)) *
              ovMinusProd hN β D h factors (s.erase v₀) (σ ∘ eM2)) -
          ∑ u ∈ (s.erase v₀).filter (fun u ↦ factors.get u = .tk k₀ ∧ y = freshR2 n L u),
            scaledVarA2 N S β D h *
              nuDisorderReplica (N := N) (S := S) β D h
                (evalProd β D h factors ((s.erase v₀).erase u))
      else 0) := by
  classical
  let e := freshEmb n factors.length; let r₁ := freshR1 n factors.length
  let r₂ := freshR2 n factors.length; let p := fixedPointP S β D h
  have hbr := tklDiff_to_nu_basisTkl D h hβ0 hβ factors s hv₀ k₀ hy1 hy2
  have htail : isOrderNO ((s.card : ℝ) + 1) (tklDiffPairTail (S := S) β D h factors s v₀ k₀ y) := by
    by_cases hy_e : y ∈ Set.range (freshEmb n factors.length)
    · obtain ⟨_, hky_eq⟩ := hy_e
      exact tklDiffTail_emb_isOrderNO D h hβ0 hβ factors s hv₀ k₀ hno_tkl hy1 hky_eq
    · by_cases hy_r : ∃ u ∈ s.erase v₀,
          y = freshR1 n factors.length u ∨ y = freshR2 n factors.length u
      · obtain ⟨u, hu, huy⟩ := hy_r
        exact tklDiffTail_fresh_isOrderNO D h hβ0 hβ factors s hv₀ hu k₀ hno_tkl hy_e huy
      · refine (isOrderNO_congr fun N hN ↦ ?_).mp (isOrderNO_zero ((s.card : ℝ) + 1))
        have hflt : (s.erase v₀).filter (fun u ↦ factors.get u = .tk k₀ ∧ y = r₂ u) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun u hu ⟨_, hyu⟩ ↦ hy_r ⟨u, hu, Or.inr hyu⟩
        dsimp only [tklDiffPairTail, ovProd]; simp only [hN, ↓reduceIte]
        rw [hflt, Finset.sum_empty, sub_zero, nuDisorderReplica_def]
        exact (integral_eq_zero_of_ae (Eventually.of_forall fun g ↦
          quenchedExpect_tkl_mul_eq_zero β D h g hy1.symm _ fun σ τ hst ↦
            Finset.prod_congr rfl fun v hv ↦
              basisOverlapFactor_eq_of_comp p (fixedPointQ S β D h) e (factors.get v)
                (r₁ := r₁ v) (r₂ := r₂ v) σ τ (hst (r₁ v) fun h0 ↦ hy_r ⟨v, hv, Or.inl h0.symm⟩)
                (hst (r₂ v) fun h0 ↦ hy_r ⟨v, hv, Or.inr h0.symm⟩)
                fun j ↦ hst (e j) fun h0 ↦ hy_e ⟨j, h0⟩)).symm
  refine (isOrderNO_congr fun N hN ↦ ?_).mp (isOrderNO_add hbr htail)
  dsimp only [tklDiffPairTail]; simp only [hN, ↓reduceDIte, ↓reduceIte]; ring


end Papers.arxiv_2312_15774
