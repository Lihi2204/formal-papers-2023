module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lixiang Chen, Edwin R. van Dam, Changjiang
   Bu, "Spectra of power hypergraphs and signed graphs via parity-closed walks",
   arXiv:2302.10496 (v1), https://arxiv.org/abs/2302.10496v1, DOI:
   https://doi.org/10.1016/j.jcta.2024.105909. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_10496.SignedWalks
public import Papers.arxiv_2302_10496.SpanningTrees

import Mathlib.Data.Fintype.Perm
import Mathlib.Logic.Equiv.Sum

/-!
# Spectral Moment Coefficients and Parity-Closed Walk Formula (Section 4.3)

This module completes Section 4 of `arXiv:2302.10496` (v1), proving:

1. **Fiber cardinality and outdegree product** (eqs. (4.10)–(4.11), `sp21feb.tex`:609–620):
   `card_rootedFamiliesWithArcMult_powerEulerian` and `prod_outdeg_powerEulerian`.
2. **Power-hypergraph spectral moment coefficient formula** (Lemma 4.7):
   `hypergraphMomentCoeff_powerHypergraph_eq` and `motifHypergraphMomentCoeff_eq`.
3. **Tree specialization** (Lemma 4.6):
   `hypergraphMomentCoeff_powerHypergraph_tree`.
4. **Power-hypergraph spectral moment formula** (Proposition 4.8):
   `powerSpectralMoment_eq_powerMomentFormula`, together with the `d = 0` boundary witness
   `powerSpectralMoment_zero_ne_powerMomentFormula`.

All results in this module hold under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), including Proposition 4.8 via `Hypermatrix.exists_hypermatrixDetPoly` and
`Hypermatrix.spectralMoment_eq_shaoQiHuTraceSum` (both proved in
`PaperLib.LinearAlgebra.NonnegativeTensor` under standard Lean axioms).
-/

public section

namespace Papers.arxiv_2302_10496

open scoped BigOperators Finset

/-! ### 1. Combinatorial Counting Helpers for Eq. (4.10) -/

/-- Product over `PowerVert H k` split across original and cored vertices. -/
private lemma prod_powerVert {W M : Type*} [Fintype W] [CommMonoid M]
    (H : SimpleGraph W) [Fintype H.edgeSet] (k : ℕ) (f : PowerVert H k → M) :
    (∏ r : PowerVert H k, f r) =
      (∏ i : W, f (Sum.inl i)) * ∏ p : H.edgeSet × Fin (k - 2), f (Sum.inr p) := by
  let instSum : Fintype (PowerVert H k) :=
    @instFintypeSum W (H.edgeSet × Fin (k - 2)) _ inferInstance
  rw [Subsingleton.elim (instFintypePowerVert H k) instSum]
  exact @Fintype.prod_sum_type W (H.edgeSet × Fin (k - 2)) M _ _ _ f

/-- Ordered `(k - 1)`-tails rooted at `r` whose combined range with `r` equals the `k`-uniform
hyperedge `powerHyperedge H k e`. -/
private abbrev EdgeTail {W : Type*} (H : SimpleGraph W) (k : ℕ) (e : H.edgeSet)
    (r : PowerVert H k) : Type _ :=
  { tail : Fin (k - 1) → PowerVert H k //
    Set.range (Hypermatrix.rootedIdx r tail) = powerHyperedge H k e }

private noncomputable instance instFintypeEdgeTail {W : Type*} [Fintype W] (H : SimpleGraph W)
    (k : ℕ) (e : H.edgeSet) (r : PowerVert H k) : Fintype (EdgeTail H k e r) :=
  Fintype.ofFinite (EdgeTail H k e r)

/-- For `2 ≤ k` and `r ∈ powerHyperedge H k e`, there are `(k - 1)!` ordered tails in
`EdgeTail H k e r`. -/
private lemma card_edgeTail {W : Type*} [Fintype W] (H : SimpleGraph W)
    {k : ℕ} (hk : 2 ≤ k) (e : H.edgeSet) {r : PowerVert H k} (hr : r ∈ powerHyperedge H k e) :
    Fintype.card (EdgeTail H k e r) = (k - 1).factorial := by
  classical
  let S : Finset (PowerVert H k) := (powerHyperedgeFinset H k e).erase r
  have hS_card : #S = k - 1 := by
    rw [Finset.card_erase_of_mem ((mem_powerHyperedgeFinset_iff H k e r).mpr hr),
      card_powerHyperedgeFinset H hk e]
  let eS : S ≃ Fin (k - 1) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hS_card)
  have hmem_S : ∀ (tail : EdgeTail H k e r) (t : Fin (k - 1)), tail.1 t ∈ S := by
    intro tail t
    have hinj := rootedIdx_injective_of_range_eq_powerHyperedge hk tail.2
    have hsucc : Hypermatrix.rootedIdx r tail.1 ⟨t.1 + 1, by omega⟩ = tail.1 t := by
      simp [Hypermatrix.rootedIdx_apply]
    have h0 : Hypermatrix.rootedIdx r tail.1 ⟨0, by omega⟩ = r := by
      simp [Hypermatrix.rootedIdx_apply]
    have hmem : tail.1 t ∈ powerHyperedge H k e :=
      tail.2.subset ⟨⟨t.1 + 1, by omega⟩, hsucc⟩
    have hne : tail.1 t ≠ r := fun heq ↦ by
      have hidx := hinj (hsucc.trans (heq.trans h0.symm))
      have hval := congrArg Fin.val hidx
      simp at hval
    exact Finset.mem_erase.mpr ⟨hne, (mem_powerHyperedgeFinset_iff H k e _).mpr hmem⟩
  have hbij : ∀ tail : EdgeTail H k e r,
      Function.Bijective (fun t : Fin (k - 1) ↦ eS ⟨tail.1 t, hmem_S tail t⟩) := by
    intro tail
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
    intro t₁ t₂ h
    have hinj := rootedIdx_injective_of_range_eq_powerHyperedge hk tail.2
    have hval : tail.1 t₁ = tail.1 t₂ := congrArg Subtype.val (eS.injective h)
    have hs1 : Hypermatrix.rootedIdx r tail.1 ⟨t₁.1 + 1, by omega⟩ = tail.1 t₁ := by
      simp [Hypermatrix.rootedIdx_apply]
    have hs2 : Hypermatrix.rootedIdx r tail.1 ⟨t₂.1 + 1, by omega⟩ = tail.1 t₂ := by
      simp [Hypermatrix.rootedIdx_apply]
    have hidx := hinj (hs1.trans (hval.trans hs2.symm))
    exact Fin.ext (by have := congrArg Fin.val hidx; simp at this; omega)
  have hrange_inv : ∀ σ : Equiv.Perm (Fin (k - 1)),
      Set.range (Hypermatrix.rootedIdx r (fun t ↦ (eS.symm (σ t)).1)) =
        powerHyperedge H k e := by
    intro σ
    ext x
    constructor
    · rintro ⟨idx, rfl⟩
      rw [Hypermatrix.rootedIdx_apply]
      split_ifs with h0
      · exact hr
      · exact (mem_powerHyperedgeFinset_iff H k e _).mp
          (Finset.mem_erase.mp (eS.symm (σ _)).2).2
    · intro hx
      by_cases hxr : x = r
      · exact ⟨⟨0, by omega⟩, by simp [Hypermatrix.rootedIdx_apply, hxr]⟩
      · have hxS : x ∈ S :=
          Finset.mem_erase.mpr ⟨hxr, (mem_powerHyperedgeFinset_iff H k e x).mpr hx⟩
        let t : Fin (k - 1) := σ.symm (eS ⟨x, hxS⟩)
        refine ⟨⟨t.1 + 1, by omega⟩, ?_⟩
        simp only [Hypermatrix.rootedIdx_apply, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          ↓reduceDIte, Nat.add_sub_cancel, Fin.eta]
        rw [σ.apply_symm_apply]
        exact congrArg Subtype.val (eS.symm_apply_apply ⟨x, hxS⟩)
  have hequiv : EdgeTail H k e r ≃ Equiv.Perm (Fin (k - 1)) :=
    { toFun := fun tail ↦ Equiv.ofBijective _ (hbij tail)
      invFun := fun σ ↦ ⟨fun t ↦ (eS.symm (σ t)).1, hrange_inv σ⟩
      left_inv := fun tail ↦ Subtype.ext (funext fun t ↦ by
        change (eS.symm (eS ⟨tail.1 t, hmem_S tail t⟩)).1 = tail.1 t
        rw [eS.symm_apply_apply])
      right_inv := fun σ ↦ Equiv.ext fun t ↦ by
        change eS ⟨(eS.symm (σ t)).1, _⟩ = σ t
        have hsub : (⟨(eS.symm (σ t)).1, _⟩ : S) = eS.symm (σ t) := Subtype.ext rfl
        rw [hsub, eS.apply_symm_apply] }
  rw [Fintype.card_congr hequiv, Fintype.card_perm, Fintype.card_fin]

/-- Sequences `Fin N → W` realizing prescribed letter multiplicities `c : W → ℕ`. -/
private abbrev MultinomialSeq {W : Type*} [DecidableEq W] (c : W → ℕ) (N : ℕ) :
    Type _ :=
  { nb : Fin N → W // ∀ j : W, #{s : Fin N | nb s = j} = c j }

/-- Multinomial sequence count via fiber decomposition of `Equiv.Perm (Fin N)`:
`|MultinomialSeq c N| * ∏ j, (c j)! = N!` whenever `∑ j, c j = N`. -/
private lemma card_multinomialSeq_mul_prod_factorial {W : Type*} [Fintype W] [DecidableEq W]
    (c : W → ℕ) {N : ℕ} (hN : ∑ j : W, c j = N) :
    Fintype.card (MultinomialSeq c N) * ∏ j : W, (c j).factorial = N.factorial := by
  classical
  have hsigma : Fintype.card (Σ j : W, Fin (c j)) = N := by
    simp [Fintype.card_sigma, hN]
  let e₀ : (Σ j : W, Fin (c j)) ≃ Fin N := Fintype.equivFinOfCardEq hsigma
  let proj : Equiv.Perm (Fin N) → MultinomialSeq c N := fun σ ↦
    ⟨fun s ↦ (e₀.symm (σ s)).1, fun j ↦ by
      rw [← Fintype.card_fin (c j), ← Finset.card_univ]
      refine Finset.card_bij (fun s hs ↦
        have h1 : (e₀.symm (σ s)).1 = j := (Finset.mem_filter.mp hs).2
        Fin.cast (congrArg c h1) (e₀.symm (σ s)).2)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun s₁ hs₁ s₂ hs₂ heq ↦ ?_)
        (fun t _ ↦ ⟨σ.symm (e₀ ⟨j, t⟩), ?_, ?_⟩)
      · have hp1 : (e₀.symm (σ s₁)).1 = j := (Finset.mem_filter.mp hs₁).2
        have hp2 : (e₀.symm (σ s₂)).1 = j := (Finset.mem_filter.mp hs₂).2
        have hsig : e₀.symm (σ s₁) = e₀.symm (σ s₂) := by
          rcases hq1 : e₀.symm (σ s₁) with ⟨j₁, t₁⟩
          rcases hq2 : e₀.symm (σ s₂) with ⟨j₂, t₂⟩
          simp only [hq1] at hp1
          simp only [hq2] at hp2
          subst hp1 hp2
          have ht : t₁ = t₂ := by
            have hval : (e₀.symm (σ s₁)).2.1 = (e₀.symm (σ s₂)).2.1 := congrArg Fin.val heq
            rw [hq1, hq2] at hval
            exact Fin.ext hval
          rw [ht]
        exact σ.injective (e₀.symm.injective hsig)
      · simp [Finset.mem_filter]
      · ext
        change (e₀.symm (σ (σ.symm (e₀ ⟨j, t⟩)))).2.1 = t.1
        rw [σ.apply_symm_apply, e₀.symm_apply_apply]⟩
  have htot : #(Finset.univ : Finset (Equiv.Perm (Fin N))) = N.factorial := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  have hpart := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Equiv.Perm (Fin N))))
    (t := (Finset.univ : Finset (MultinomialSeq c N)))
    (f := proj) (fun _ _ ↦ Finset.mem_univ _)
  have hfiber : ∀ nb : MultinomialSeq c N,
      #(Finset.univ.filter fun σ : Equiv.Perm (Fin N) ↦ proj σ = nb) =
        ∏ j : W, (c j).factorial := by
    intro nb
    let α : ∀ j : W, { s : Fin N // nb.1 s = j } ≃ Fin (c j) := fun j ↦
      Fintype.equivFinOfCardEq (by
        rw [Fintype.card_subtype]
        exact nb.2 j)
    let β : Fin N ≃ (Σ j : W, Fin (c j)) :=
      (Equiv.sigmaFiberEquiv nb.1).symm.trans (Equiv.sigmaCongrRight α)
    have hβ_fst : ∀ s : Fin N, (β s).1 = nb.1 s := fun _ ↦ rfl
    have hβ_symm : ∀ p : Σ j : W, Fin (c j), nb.1 (β.symm p) = p.1 := fun p ↦ by
      have h := hβ_fst (β.symm p)
      rw [β.apply_symm_apply] at h
      exact h.symm
    have hprod_card : Fintype.card (∀ j : W, Equiv.Perm (Fin (c j))) =
        ∏ j : W, (c j).factorial := by
      rw [Fintype.card_pi]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Fintype.card_perm, Fintype.card_fin]
    rw [← hprod_card, ← Finset.card_univ]
    symm
    refine Finset.card_bij
      (fun τ _ ↦ β.trans ((Equiv.sigmaCongrRight τ).trans e₀))
      (fun τ _ ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        apply Subtype.ext; funext s
        change (e₀.symm (e₀ (Equiv.sigmaCongrRight τ (β s)))).1 = nb.1 s
        rw [e₀.symm_apply_apply]
        exact hβ_fst s)
      (fun τ₁ _ τ₂ _ heq ↦ by
        funext j
        refine Equiv.ext fun t ↦ ?_
        have h := Equiv.congr_fun heq (β.symm ⟨j, t⟩)
        have h' : Equiv.sigmaCongrRight τ₁ (β (β.symm ⟨j, t⟩)) =
            Equiv.sigmaCongrRight τ₂ (β (β.symm ⟨j, t⟩)) := e₀.injective h
        rw [β.apply_symm_apply] at h'
        change (⟨j, τ₁ j t⟩ : Σ j, Fin (c j)) = ⟨j, τ₂ j t⟩ at h'
        exact eq_of_heq (Sigma.mk.inj h').2)
      (fun σ hσ ↦ ?_)
    have hσ' : ∀ s : Fin N, (e₀.symm (σ s)).1 = nb.1 s :=
      congrFun (congrArg Subtype.val (Finset.mem_filter.mp hσ).2)
    let γ : Equiv.Perm (Σ j : W, Fin (c j)) := β.symm.trans (σ.trans e₀.symm)
    have hγ_fst : ∀ p : Σ j : W, Fin (c j), (γ p).1 = p.1 := fun p ↦ by
      change (e₀.symm (σ (β.symm p))).1 = p.1
      rw [hσ', hβ_symm]
    have hγ_symm_fst : ∀ p : Σ j : W, Fin (c j), (γ.symm p).1 = p.1 := fun p ↦ by
      have h := hγ_fst (γ.symm p)
      rw [γ.apply_symm_apply] at h
      exact h.symm
    have hmk_cast : ∀ (j : W) (p : Σ j : W, Fin (c j)) (hp : p.1 = j),
        (⟨j, Fin.cast (congrArg c hp) p.2⟩ : Σ j : W, Fin (c j)) = p := by
      rintro j ⟨j', t'⟩ hp
      dsimp only at hp ⊢
      subst hp
      rfl
    let τ : ∀ j : W, Equiv.Perm (Fin (c j)) := fun j ↦
      { toFun := fun t ↦ Fin.cast (congrArg c (hγ_fst ⟨j, t⟩)) (γ ⟨j, t⟩).2
        invFun := fun t ↦ Fin.cast (congrArg c (hγ_symm_fst ⟨j, t⟩)) (γ.symm ⟨j, t⟩).2
        left_inv := fun t ↦ by
          ext
          change (γ.symm ⟨j, Fin.cast (congrArg c (hγ_fst ⟨j, t⟩)) (γ ⟨j, t⟩).2⟩).2.1 = t.1
          rw [hmk_cast j (γ ⟨j, t⟩) (hγ_fst ⟨j, t⟩), γ.symm_apply_apply]
        right_inv := fun t ↦ by
          ext
          change (γ ⟨j, Fin.cast (congrArg c (hγ_symm_fst ⟨j, t⟩)) (γ.symm ⟨j, t⟩).2⟩).2.1 = t.1
          rw [hmk_cast j (γ.symm ⟨j, t⟩) (hγ_symm_fst ⟨j, t⟩), γ.apply_symm_apply] }
    refine ⟨τ, Finset.mem_univ _, ?_⟩
    refine Equiv.ext fun s ↦ ?_
    have hγ_eq : Equiv.sigmaCongrRight τ (β s) = γ (β s) := by
      rcases β s with ⟨j, t⟩
      exact hmk_cast j (γ ⟨j, t⟩) (hγ_fst ⟨j, t⟩)
    change e₀ (Equiv.sigmaCongrRight τ (β s)) = σ s
    rw [hγ_eq]
    change e₀ (e₀.symm (σ (β.symm (β s)))) = σ s
    rw [β.symm_apply_apply, e₀.apply_symm_apply]
  rw [htot] at hpart
  rw [hpart, Finset.sum_congr rfl (fun nb _ ↦ hfiber nb), Finset.sum_const, Finset.card_univ,
    smul_eq_mul]

/-- Row length `(∑ u, m r u) / (k - 1)` of an arc-multiplicity matrix `m` at vertex `r`. -/
private noncomputable abbrev rowLen {W : Type*} [Fintype W] {H : SimpleGraph W} {k : ℕ}
    (m : PowerVert H k → PowerVert H k → ℕ) (r : PowerVert H k) : ℕ :=
  (∑ u : PowerVert H k, m r u) / (k - 1)

/-- Row-local tuple sequences at vertex `r : PowerVert H k` realizing row `m r` of an Eulerian
arc-multiplicity matrix `m`. -/
private abbrev PowerRowValid {W : Type*} [Fintype W] (H : SimpleGraph W) (k : ℕ)
    (m : PowerVert H k → PowerVert H k → ℕ) (r : PowerVert H k) : Type _ :=
  { g : Fin (rowLen m r) → (Fin (k - 1) → PowerVert H k) //
    (∀ s : Fin (rowLen m r),
      Set.range (Hypermatrix.rootedIdx r (g s)) ∈ (powerHypergraph H k).edgeSet) ∧
      ∀ u : PowerVert H k,
        (∑ s : Fin (rowLen m r), @Finset.card _ (@Finset.filter _
          (fun t : Fin (k - 1) ↦ g s t = u) (Classical.decPred _) Finset.univ)) = m r u }

private noncomputable instance instFintypePowerRowValid {W : Type*} [Fintype W] (H : SimpleGraph W)
    (k : ℕ) (m : PowerVert H k → PowerVert H k → ℕ) (r : PowerVert H k) :
    Fintype (PowerRowValid H k m r) :=
  Fintype.ofFinite (PowerRowValid H k m r)

/-- Eq. (4.10) (`sp21feb.tex`:609–611): for `3 ≤ k` and `m ∈ 𝔇_{ℓk}(H^{(k)})`, the number of
covering rooted tuple families in `ℱ_{ℓk}(H^{(k)})` with arc-multiplicity matrix `m` equals
`((k - 1)!)^(ℓk) * (∏_{i ∈ W} d*_i!) / ∏_{i, j ∈ W} m*(i, j)!`. -/
theorem card_rootedFamiliesWithArcMult_powerEulerian {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} {k ℓ : ℕ} (hk : 3 ≤ k)
    {m : PowerVert H k → PowerVert H k → ℕ}
    (hm : m ∈ powerEulerianArcMults H k (ℓ * k)) :
    (#(rootedFamiliesWithArcMult (powerHypergraph H k) k (ℓ * k) m) : ℝ) =
      (((k - 1).factorial : ℝ) ^ (ℓ * k)) *
        (∏ i : W,
          (((DirectedMultigraph.ofArcMult (restrictArcMult m)).outdeg i).factorial : ℝ)) /
        ((DirectedMultigraph.ofArcMult (restrictArcMult m)).arcMultFactorialProd : ℝ) := by
  classical
  have hk2 : 2 ≤ k := by omega
  set mStar := restrictArcMult m
  have hlift : liftArcMult H k mStar = m := liftArcMult_restrictArcMult hk hm
  obtain ⟨hsupp, _⟩ := restrictArcMult_supp_and_even hk hm
  have hrow_div : ∀ r : PowerVert H k, ∑ u : PowerVert H k, m r u = rowLen m r * (k - 1) := by
    rcases (mem_eulerianArcMults_iff (powerHypergraph H k) k (ℓ * k) m).mp
        ((mem_powerEulerianArcMults_iff H k (ℓ * k) m).mp hm) with ⟨L₀, _, _, rfl⟩
    intro r
    have h := sum_rootedTupleArcMult_right L₀ r
    dsimp only [rowLen]
    rw [h, Nat.mul_div_cancel _ (by omega : 0 < k - 1)]
  have hlenR_sum : ∑ r : PowerVert H k, rowLen m r = ℓ * k := by
    rcases (mem_eulerianArcMults_iff (powerHypergraph H k) k (ℓ * k) m).mp
        ((mem_powerEulerianArcMults_iff H k (ℓ * k) m).mp hm) with
      ⟨L₀, _, _, hL₀m⟩
    have htot : ∑ r : PowerVert H k, ∑ u : PowerVert H k, m r u = (ℓ * k) * (k - 1) := by
      rw [← hL₀m]; exact sum_sum_rootedTupleArcMult L₀
    simp_rw [hrow_div, ← Finset.sum_mul] at htot
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < k - 1) htot
  have hlenR_inl : ∀ i : W, rowLen m (Sum.inl i) = ∑ j : W, mStar i j := fun i ↦ by
    dsimp only [rowLen]
    conv_lhs => arg 1; rw [← hlift]
    rw [sum_out_liftArcMult_inl hk hsupp i, Nat.mul_div_cancel_left _ (by omega : 0 < k - 1)]
  let cNat : H.edgeSet → ℕ := fun e ↦
    Sym2.lift ⟨fun a b ↦ (mStar a b + mStar b a) / 2, fun _ _ ↦ by dsimp only; rw [add_comm]⟩ e.1
  have hcNat_pos : ∀ e : H.edgeSet, 1 ≤ cNat e := fun ⟨e, he⟩ ↦ by
    induction e using Sym2.ind with
    | _ a b =>
      have hab : H.Adj a b := H.mem_edgeSet.mp he
      have hcore := powerEulerian_core_arcMult hk hm hab ⟨0, by omega⟩
      have hc_val : cNat ⟨s(a, b), he⟩ = (mStar a b + mStar b a) / 2 := rfl
      rw [hc_val]
      simp only [mStar, restrictArcMult_apply] at *
      omega
  have hlenR_inr : ∀ (e : H.edgeSet) (idx : Fin (k - 2)),
      rowLen m (Sum.inr (e, idx)) = cNat e := fun ⟨e, he⟩ idx ↦ by
    induction e using Sym2.ind with
    | _ a b =>
      dsimp only [rowLen]
      conv_lhs => arg 1; rw [← hlift]
      rw [sum_out_liftArcMult_inr hk mStar (H.mem_edgeSet.mp he) idx,
        Nat.mul_div_cancel_left _ (by omega : 0 < k - 1)]
      rfl
  have hlist_sum_ofFn : ∀ {n : ℕ} (g : Fin n → (Fin (k - 1) → PowerVert H k))
      (u : PowerVert H k),
      (((List.ofFn g).map fun α ↦ @Finset.card _ (@Finset.filter _ (fun t : Fin (k - 1) ↦ α t = u)
        (Classical.decPred _) Finset.univ)).sum) =
        ∑ s : Fin n, @Finset.card _ (@Finset.filter _ (fun t : Fin (k - 1) ↦ g s t = u)
          (Classical.decPred _) Finset.univ) := by
    intro n
    induction n with
    | zero => intro g u; simp
    | succ n ih =>
      intro g u
      rw [List.ofFn_succ, List.map_cons, List.sum_cons, Fin.sum_univ_succ, ih]
  have hcard_prod : #(rootedFamiliesWithArcMult (powerHypergraph H k) k (ℓ * k) m) =
      ∏ r : PowerVert H k, Fintype.card (PowerRowValid H k m r) := by
    rw [← Fintype.card_pi, ← Finset.card_univ]
    refine Finset.card_bij
      (fun L hL r ↦
        have hLr : (L.1 r).length = rowLen m r := by
          have hLm := (mem_rootedFamiliesWithArcMult_iff _ _ _ _ L).mp hL |>.2
          have h1 := sum_rootedTupleArcMult_right L r
          rw [hLm] at h1
          dsimp only [rowLen]
          rw [h1, Nat.mul_div_cancel _ (by omega : 0 < k - 1)]
        ⟨fun s ↦ (L.1 r)[s.1]'(by have := s.2; omega),
          fun s ↦ ((isCoveringRootedFamily_iff _ _ _ L).mp
            ((mem_rootedFamiliesWithArcMult_iff _ _ _ _ L).mp hL).1).1 r _
            (List.getElem_mem _),
          fun u ↦ by
            have hLm := (mem_rootedFamiliesWithArcMult_iff _ _ _ _ L).mp hL |>.2
            rw [← hlist_sum_ofFn]
            have hofFn : List.ofFn
                (fun s : Fin (rowLen m r) ↦ (L.1 r)[s.1]'(by have := s.2; omega)) = L.1 r := by
              apply List.ext_getElem (by simp [hLr])
              intro n h1 h2; simp
            rw [hofFn, ← hLm, Hypermatrix.rootedTupleArcMult_def]⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun L₁ hL₁ L₂ hL₂ heq ↦ by
        apply Subtype.ext; funext r
        have hlen1 : (L₁.1 r).length = rowLen m r := by
          have hLm := (mem_rootedFamiliesWithArcMult_iff _ _ _ _ L₁).mp hL₁ |>.2
          have h1 := sum_rootedTupleArcMult_right L₁ r
          rw [hLm] at h1; dsimp only [rowLen]; rw [h1, Nat.mul_div_cancel _ (by omega : 0 < k - 1)]
        have hlen2 : (L₂.1 r).length = rowLen m r := by
          have hLm := (mem_rootedFamiliesWithArcMult_iff _ _ _ _ L₂).mp hL₂ |>.2
          have h1 := sum_rootedTupleArcMult_right L₂ r
          rw [hLm] at h1; dsimp only [rowLen]; rw [h1, Nat.mul_div_cancel _ (by omega : 0 < k - 1)]
        apply List.ext_getElem (hlen1.trans hlen2.symm)
        intro n hn1 _
        exact congrFun (congrArg Subtype.val (congrFun heq r)) ⟨n, hlen1 ▸ hn1⟩)
      (fun F _ ↦ by
        let L : Hypermatrix.RootedTupleFamily (PowerVert H k) k (ℓ * k) :=
          ⟨fun r ↦ List.ofFn (F r).1, by simp [List.length_ofFn, ← hlenR_sum]⟩
        refine ⟨L, (mem_rootedFamiliesWithArcMult_iff _ _ _ _ L).mpr
          ⟨(isCoveringRootedFamily_iff _ _ _ L).mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
        · intro r tail htail
          obtain ⟨s, rfl⟩ := List.mem_ofFn.mp htail
          exact (F r).2.1 s
        · intro edge hedge
          obtain ⟨e, rfl⟩ := (mem_edgeSet_powerHypergraph_iff H k edge).mp hedge
          let r₀ : PowerVert H k := Sum.inr (e, ⟨0, by omega⟩)
          have hpos : 0 < rowLen m r₀ := by
            rw [hlenR_inr e ⟨0, by omega⟩]; exact hcNat_pos e
          let s₀ : Fin (rowLen m r₀) := ⟨0, hpos⟩
          obtain ⟨e', he'⟩ := (mem_edgeSet_powerHypergraph_iff H k _).mp ((F r₀).2.1 s₀)
          have hr₀_mem : r₀ ∈ powerHyperedge H k e' :=
            he'.symm.subset ⟨⟨0, by omega⟩, by simp [Hypermatrix.rootedIdx_apply]⟩
          have hee : e' = e := mem_powerHyperedge_unique_of_inr hr₀_mem
          exact ⟨r₀, (F r₀).1 s₀, List.mem_ofFn.mpr ⟨s₀, rfl⟩, (hee ▸ he').symm⟩
        · funext r u
          rw [Hypermatrix.rootedTupleArcMult_def]
          dsimp only [L]
          rw [hlist_sum_ofFn, (F r).2.2 u]
        · funext r; apply Subtype.ext; funext s; simp [L])
  have hcard_inr : ∀ (e : H.edgeSet) (idx : Fin (k - 2)),
      Fintype.card (PowerRowValid H k m (Sum.inr (e, idx))) =
        ((k - 1).factorial) ^ rowLen m (Sum.inr (e, idx)) := by
    intro e idx
    set r := (Sum.inr (e, idx) : PowerVert H k)
    have hr_mem : r ∈ powerHyperedge H k e := (mem_powerHyperedge_inr_iff H k e _).mpr rfl
    have hequiv : PowerRowValid H k m r ≃ (Fin (rowLen m r) → EdgeTail H k e r) :=
      { toFun := fun g s ↦ ⟨g.1 s, by
          obtain ⟨e', he'⟩ := (mem_edgeSet_powerHypergraph_iff H k _).mp (g.2.1 s)
          have hmem : r ∈ powerHyperedge H k e' :=
            he'.symm.subset ⟨⟨0, by omega⟩, by simp [Hypermatrix.rootedIdx_apply]⟩
          have hee : e' = e := mem_powerHyperedge_unique_of_inr hmem
          exact (hee ▸ he').symm⟩
        invFun := fun f ↦ ⟨fun s ↦ (f s).1,
          fun s ↦ (mem_edgeSet_powerHypergraph_iff H k _).mpr ⟨e, (f s).2.symm⟩,
          fun u ↦ by
            have hhit : ∀ s : Fin (rowLen m r),
                @Finset.card _ (@Finset.filter _ (fun t : Fin (k - 1) ↦ (f s).1 t = u)
                  (Classical.decPred _) Finset.univ) =
                  if u ∈ powerHyperedge H k e ∧ u ≠ r then 1 else 0 := fun s ↦ by
              rw [tail_hit_card_of_range_eq_powerHyperedge hk2 (f s).2]
              split_ifs <;> rfl
            rw [Finset.sum_congr rfl fun s _ ↦ hhit s, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, smul_eq_mul]
            change rowLen m r * _ = m r u
            rw [hlenR_inr e idx, ← hlift]
            rcases e with ⟨e₀, he₀⟩
            induction e₀ using Sym2.ind with
            | _ a b =>
              have hab : H.Adj a b := H.mem_edgeSet.mp he₀
              by_cases hu : u ∈ powerHyperedge H k ⟨s(a, b), he₀⟩ ∧ u ≠ r
              · have hite : (if u ∈ powerHyperedge H k ⟨s(a, b), he₀⟩ ∧ u ≠ r
                    then 1 else 0) = 1 := by
                  split_ifs; rfl
                rw [hite, mul_one]
                exact (liftArcMult_inr_of_mem H k mStar hab idx hu.1 hu.2.symm).symm
              · simp only [hu, ↓reduceIte, mul_zero]
                by_cases hur : u = r
                · subst hur; exact (liftArcMult_self H k mStar _).symm
                · have hnot : u ∉ powerHyperedge H k ⟨s(a, b), he₀⟩ :=
                    fun h ↦ hu ⟨h, hur⟩
                  exact (liftArcMult_inr_of_not_mem H k mStar idx hnot).symm⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ funext fun _ ↦ Subtype.ext rfl }
    rw [Fintype.card_congr hequiv, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, card_edgeTail H hk2 e hr_mem]
  have hcard_inl : ∀ i : W,
      Fintype.card (PowerRowValid H k m (Sum.inl i)) * ∏ j : W, (mStar i j).factorial =
        ((k - 1).factorial) ^ rowLen m (Sum.inl i) * (rowLen m (Sum.inl i)).factorial := by
    intro i
    set r := (Sum.inl i : PowerVert H k)
    set d_i := rowLen m r
    have hd_i : ∑ j : W, mStar i j = d_i := (hlenR_inl i).symm
    have hnb_adj : ∀ (nb : MultinomialSeq (mStar i) d_i) (s : Fin d_i),
        H.Adj i (nb.1 s) := fun nb s ↦ by
      by_contra hnot
      have h0 : mStar i (nb.1 s) = 0 := hsupp i (nb.1 s) hnot
      have hpos : 0 < #{s' : Fin d_i | nb.1 s' = nb.1 s} :=
        Finset.card_pos.mpr ⟨s, by simp⟩
      rw [nb.2 (nb.1 s), h0] at hpos
      exact Nat.lt_irrefl 0 hpos
    have hg_nb : ∀ (g : PowerRowValid H k m r) (s : Fin d_i),
        ∃ j : W, ∃ hij : H.Adj i j,
          Set.range (Hypermatrix.rootedIdx r (g.1 s)) =
            powerHyperedge H k ⟨s(i, j), H.mem_edgeSet.mpr hij⟩ := by
      intro g s
      obtain ⟨e, he⟩ := (mem_edgeSet_powerHypergraph_iff H k _).mp (g.2.1 s)
      have hr_mem : Sum.inl i ∈ powerHyperedge H k e :=
        he.symm.subset ⟨⟨0, by omega⟩, by simp [Hypermatrix.rootedIdx_apply, r]⟩
      have hi_mem : i ∈ e.1 := (mem_powerHyperedge_inl_iff H k e i).mp hr_mem
      let j := Sym2.Mem.other hi_mem
      have hs : s(i, j) = e.1 := Sym2.other_spec hi_mem
      have hij : H.Adj i j := H.mem_edgeSet.mp (hs.symm ▸ e.2)
      have he_eq : e = ⟨s(i, j), H.mem_edgeSet.mpr hij⟩ := Subtype.ext hs.symm
      exact ⟨j, hij, he_eq ▸ he.symm⟩
    have hg_nb_unique : ∀ (j₁ j₂ : W) (h₁ : H.Adj i j₁) (h₂ : H.Adj i j₂),
        powerHyperedge H k ⟨s(i, j₁), H.mem_edgeSet.mpr h₁⟩ =
          powerHyperedge H k ⟨s(i, j₂), H.mem_edgeSet.mpr h₂⟩ → j₁ = j₂ := by
      intro j₁ j₂ _ h₂ heq
      have hs := congrArg Subtype.val (powerHyperedge_injective H k heq)
      rcases Sym2.eq_iff.mp hs with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exact absurd h (H.ne_of_adj h₂)
    let rowSigma : Type _ :=
      Σ nb : MultinomialSeq (mStar i) d_i,
        ∀ s : Fin d_i, EdgeTail H k ⟨s(i, nb.1 s), H.mem_edgeSet.mpr (hnb_adj nb s)⟩ r
    let toSigma : PowerRowValid H k m r → rowSigma := fun g ↦
      let nbFn : Fin d_i → W := fun s ↦ Classical.choose (hg_nb g s)
      have hnb_spec : ∀ s : Fin d_i, ∃ hij : H.Adj i (nbFn s),
          Set.range (Hypermatrix.rootedIdx r (g.1 s)) =
            powerHyperedge H k ⟨s(i, nbFn s), H.mem_edgeSet.mpr hij⟩ :=
        fun s ↦ Classical.choose_spec (hg_nb g s)
      have hnb_mult : ∀ j : W, #{s : Fin d_i | nbFn s = j} = mStar i j := fun j ↦ by
        by_cases hij : H.Adj i j
        · have hsum := g.2.2 (Sum.inl j)
          have hm_eq : m r (Sum.inl j) = mStar i j := by
            rw [← hlift, liftArcMult_inl_inl]; simp [hij]
          rw [hm_eq] at hsum
          have hterm : ∀ s : Fin d_i,
              @Finset.card _ (@Finset.filter _
                (fun t : Fin (k - 1) ↦ g.1 s t = Sum.inl j)
                (Classical.decPred _) Finset.univ) =
                if nbFn s = j then 1 else 0 := fun s ↦ by
            obtain ⟨hs_adj, hs_range⟩ := hnb_spec s
            rw [tail_hit_card_of_range_eq_powerHyperedge hk2 hs_range]
            have hne_ij : (Sum.inl j : PowerVert H k) ≠ r :=
              fun h ↦ H.ne_of_adj hij (Sum.inl.inj h).symm
            have hiff : (Sum.inl j : PowerVert H k) ∈
                powerHyperedge H k ⟨s(i, nbFn s), H.mem_edgeSet.mpr hs_adj⟩ ↔
                nbFn s = j := by
              rw [mem_powerHyperedge_inl_iff, Sym2.mem_iff]
              constructor
              · rintro (hji | hjn)
                · exact absurd hji (H.ne_of_adj hij).symm
                · exact hjn.symm
              · rintro rfl; exact Or.inr rfl
            simp [hiff, hne_ij]
          simp_rw [hterm] at hsum
          rwa [← Finset.card_filter] at hsum
        · have h0 : mStar i j = 0 := hsupp i j hij
          rw [h0, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro s _ hs
          obtain ⟨hs_adj, _⟩ := hnb_spec s
          exact hij (hs ▸ hs_adj)
      ⟨⟨nbFn, hnb_mult⟩, fun s ↦ ⟨g.1 s, (hnb_spec s).2⟩⟩
    let mkRow : rowSigma → PowerRowValid H k m r := fun ⟨nb, f⟩ ↦
      ⟨fun s ↦ (f s).1,
        fun s ↦ (mem_edgeSet_powerHypergraph_iff H k _).mpr ⟨_, (f s).2.symm⟩,
        fun u ↦ by
          have hhit : ∀ s : Fin d_i,
              @Finset.card _ (@Finset.filter _ (fun t : Fin (k - 1) ↦ (f s).1 t = u)
                (Classical.decPred _) Finset.univ) =
                if u ∈ powerHyperedge H k
                    ⟨s(i, nb.1 s), H.mem_edgeSet.mpr (hnb_adj nb s)⟩ ∧ u ≠ r
                  then 1 else 0 := fun s ↦ by
            rw [tail_hit_card_of_range_eq_powerHyperedge hk2 (f s).2]
            split_ifs <;> rfl
          rw [Finset.sum_congr rfl fun s _ ↦ hhit s]
          conv_rhs => rw [← hlift]
          cases u with
          | inl j =>
            by_cases hij : H.Adj i j
            · have hne_jr : (Sum.inl j : PowerVert H k) ≠ r :=
                fun h ↦ H.ne_of_adj hij (Sum.inl.inj h).symm
              have hiff : ∀ s : Fin d_i,
                  ((Sum.inl j : PowerVert H k) ∈ powerHyperedge H k
                    ⟨s(i, nb.1 s), H.mem_edgeSet.mpr (hnb_adj nb s)⟩ ∧
                    (Sum.inl j : PowerVert H k) ≠ r) ↔ nb.1 s = j := fun s ↦ by
                rw [mem_powerHyperedge_inl_iff, Sym2.mem_iff]
                constructor
                · rintro ⟨hji | hjn, _⟩
                  · exact absurd hji (H.ne_of_adj hij).symm
                  · exact hjn.symm
                · rintro rfl; exact ⟨Or.inr rfl, hne_jr⟩
              simp_rw [hiff]
              rw [← Finset.card_filter, nb.2 j, liftArcMult_inl_inl]
              simp [hij]
            · rw [liftArcMult_inl_inl]
              simp only [hij, ↓reduceIte]
              refine Finset.sum_eq_zero fun s _ ↦ ?_
              split_ifs with h
              · exfalso
                rcases (Sym2.mem_iff.mp ((mem_powerHyperedge_inl_iff H k _ j).mp h.1)) with
                  hji | hjn
                · exact h.2 (congrArg Sum.inl hji)
                · exact hij (hjn ▸ hnb_adj nb s)
              · rfl
          | inr p =>
            rcases p with ⟨e, idx⟩
            by_cases hi_mem : i ∈ e.1
            · let j := Sym2.Mem.other hi_mem
              have hs : s(i, j) = e.1 := Sym2.other_spec hi_mem
              have hij : H.Adj i j := H.mem_edgeSet.mp (hs.symm ▸ e.2)
              have he_eq : e = ⟨s(i, j), H.mem_edgeSet.mpr hij⟩ := Subtype.ext hs.symm
              rw [he_eq]
              have hiff : ∀ s : Fin d_i,
                  ((Sum.inr (⟨s(i, j), H.mem_edgeSet.mpr hij⟩, idx) : PowerVert H k) ∈
                    powerHyperedge H k ⟨s(i, nb.1 s), H.mem_edgeSet.mpr (hnb_adj nb s)⟩ ∧
                    (Sum.inr (⟨s(i, j), H.mem_edgeSet.mpr hij⟩, idx) : PowerVert H k) ≠ r) ↔
                    nb.1 s = j := fun s ↦ by
                rw [mem_powerHyperedge_inr_iff]
                constructor
                · rintro ⟨hp, _⟩
                  exact hg_nb_unique _ _ (hnb_adj nb s) hij
                    (congrArg (powerHyperedge H k) hp.symm)
                · intro hnb_j
                  exact ⟨Subtype.ext (by dsimp only; rw [hnb_j]), Sum.inr_ne_inl⟩
              simp_rw [hiff]
              rw [← Finset.card_filter, nb.2 j, liftArcMult_inl_inr_of_adj H k mStar hij idx]
            · rw [liftArcMult_inl_inr_of_not_mem H k mStar hi_mem idx]
              refine Finset.sum_eq_zero fun s _ ↦ ?_
              split_ifs with h
              · exfalso
                have heq : e = ⟨s(i, nb.1 s), H.mem_edgeSet.mpr (hnb_adj nb s)⟩ :=
                  (mem_powerHyperedge_unique_of_inr h.1).symm
                exact hi_mem (heq ▸ Sym2.mem_mk_left i (nb.1 s))
              · rfl⟩
    have hbij_mkRow : Function.Bijective mkRow := by
      refine ⟨?_, fun g ↦ ⟨toSigma g, Subtype.ext rfl⟩⟩
      rintro ⟨nb₁, f₁⟩ ⟨nb₂, f₂⟩ heq
      have hval : ∀ s : Fin d_i, (f₁ s).1 = (f₂ s).1 :=
        fun s ↦ congrFun (congrArg Subtype.val heq) s
      have hrng : ∀ s : Fin d_i,
          Set.range (Hypermatrix.rootedIdx r (f₁ s).1) =
            Set.range (Hypermatrix.rootedIdx r (f₂ s).1) :=
        fun s ↦ by rw [hval s]
      have hnb_eq : nb₁ = nb₂ := Subtype.ext (funext fun s ↦
        hg_nb_unique _ _ (hnb_adj nb₁ s) (hnb_adj nb₂ s)
          ((f₁ s).2.symm.trans ((hrng s).trans (f₂ s).2)))
      subst hnb_eq
      exact Sigma.ext rfl (heq_of_eq (funext fun s ↦ Subtype.ext (hval s)))
    have hsigma_equiv : PowerRowValid H k m r ≃ rowSigma :=
      (Equiv.ofBijective mkRow hbij_mkRow).symm
    have hcard_sigma : Fintype.card rowSigma =
        Fintype.card (MultinomialSeq (mStar i) d_i) * ((k - 1).factorial) ^ d_i := by
      rw [Fintype.card_sigma]
      have hconst : ∀ nb : MultinomialSeq (mStar i) d_i,
          Fintype.card (∀ s : Fin d_i,
            EdgeTail H k ⟨s(i, nb.1 s), H.mem_edgeSet.mpr (hnb_adj nb s)⟩ r) =
            ((k - 1).factorial) ^ d_i := fun nb ↦ by
        rw [Fintype.card_pi]
        have hterm : ∀ s : Fin d_i,
            Fintype.card (EdgeTail H k ⟨s(i, nb.1 s), H.mem_edgeSet.mpr (hnb_adj nb s)⟩ r) =
              (k - 1).factorial := fun s ↦
          card_edgeTail H hk2 _ ((mem_powerHyperedge_inl_iff H k _ i).mpr (Sym2.mem_mk_left _ _))
        simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [Fintype.card_congr hsigma_equiv, hcard_sigma]
    calc
      Fintype.card (MultinomialSeq (mStar i) d_i) * ((k - 1).factorial) ^ d_i *
          ∏ j : W, (mStar i j).factorial
          = ((k - 1).factorial) ^ d_i *
              (Fintype.card (MultinomialSeq (mStar i) d_i) *
                ∏ j : W, (mStar i j).factorial) := by ring
      _ = ((k - 1).factorial) ^ d_i * d_i.factorial := by
          rw [card_multinomialSeq_mul_prod_factorial (mStar i) hd_i]
  have hnat_eq : #(rootedFamiliesWithArcMult (powerHypergraph H k) k (ℓ * k) m) *
      (DirectedMultigraph.ofArcMult mStar).arcMultFactorialProd =
      ((k - 1).factorial) ^ (ℓ * k) *
        ∏ i : W, ((DirectedMultigraph.ofArcMult mStar).outdeg i).factorial := by
    rw [hcard_prod, prod_powerVert H k, DirectedMultigraph.arcMultFactorialProd_ofArcMult]
    have hinl_prod : (∏ i : W, Fintype.card (PowerRowValid H k m (Sum.inl i))) *
        (∏ i : W, ∏ j : W, (mStar i j).factorial) =
        (∏ i : W, ((k - 1).factorial) ^ rowLen m (Sum.inl i)) *
          ∏ i : W, ((DirectedMultigraph.ofArcMult mStar).outdeg i).factorial := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [hcard_inl i, DirectedMultigraph.outdeg_ofArcMult, hlenR_inl i]
    have hinr_prod : (∏ p : H.edgeSet × Fin (k - 2),
        Fintype.card (PowerRowValid H k m (Sum.inr p))) =
        ∏ p : H.edgeSet × Fin (k - 2), ((k - 1).factorial) ^ rowLen m (Sum.inr p) := by
      refine Finset.prod_congr rfl fun ⟨e, idx⟩ _ ↦ hcard_inr e idx
    calc
      (∏ i : W, Fintype.card (PowerRowValid H k m (Sum.inl i))) *
          (∏ p : H.edgeSet × Fin (k - 2), Fintype.card (PowerRowValid H k m (Sum.inr p))) *
          ∏ i : W, ∏ j : W, (mStar i j).factorial
          = ((∏ i : W, Fintype.card (PowerRowValid H k m (Sum.inl i))) *
              ∏ i : W, ∏ j : W, (mStar i j).factorial) *
              ∏ p : H.edgeSet × Fin (k - 2),
                Fintype.card (PowerRowValid H k m (Sum.inr p)) := by ring
      _ = (∏ i : W, ((k - 1).factorial) ^ rowLen m (Sum.inl i)) *
            (∏ i : W, ((DirectedMultigraph.ofArcMult mStar).outdeg i).factorial) *
            ∏ p : H.edgeSet × Fin (k - 2), ((k - 1).factorial) ^ rowLen m (Sum.inr p) := by
          rw [hinl_prod, hinr_prod]
      _ = ((∏ i : W, ((k - 1).factorial) ^ rowLen m (Sum.inl i)) *
            ∏ p : H.edgeSet × Fin (k - 2), ((k - 1).factorial) ^ rowLen m (Sum.inr p)) *
            ∏ i : W, ((DirectedMultigraph.ofArcMult mStar).outdeg i).factorial := by ring
      _ = (∏ r : PowerVert H k, ((k - 1).factorial) ^ rowLen m r) *
            ∏ i : W, ((DirectedMultigraph.ofArcMult mStar).outdeg i).factorial := by
          rw [← prod_powerVert H k (fun r ↦ ((k - 1).factorial) ^ rowLen m r)]
      _ = ((k - 1).factorial) ^ (ℓ * k) *
            ∏ i : W, ((DirectedMultigraph.ofArcMult mStar).outdeg i).factorial := by
          have hpow : (∏ r : PowerVert H k, ((k - 1).factorial) ^ rowLen m r) =
              ((k - 1).factorial) ^ ∑ r : PowerVert H k, rowLen m r := by
            induction (Finset.univ : Finset (PowerVert H k)) using Finset.induction_on with
            | empty => simp
            | @insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, pow_add, ih]
          rw [hpow, hlenR_sum]
  have hden_ne : ((DirectedMultigraph.ofArcMult mStar).arcMultFactorialProd : ℝ) ≠ 0 := by
    exact_mod_cast (DirectedMultigraph.arcMultFactorialProd_pos
      (DirectedMultigraph.ofArcMult mStar)).ne'
  rw [eq_div_iff hden_ne]
  exact_mod_cast hnat_eq

/-! ### 2. Eq. (4.11), Lemma 4.7, Lemma 4.6, and Proposition 4.8 -/

/-- Eq. (4.11) (`sp21feb.tex`:615–620): product of outdegrees of `D = ofArcMult m` for any
`m ∈ 𝔇_d(H^{(k)})` (`3 ≤ k`). -/
theorem prod_outdeg_powerEulerian {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {k d : ℕ} [DecidableEq (PowerVert H k)]
    (hk : 3 ≤ k) {m : PowerVert H k → PowerVert H k → ℕ}
    (hm : m ∈ powerEulerianArcMults H k d) :
    (∏ x : PowerVert H k, ((DirectedMultigraph.ofArcMult m).outdeg x : ℝ)) =
      ((k - 1 : ℝ) ^ (Fintype.card W + #H.edgeFinset * (k - 2))) *
        (∏ i : W, ((DirectedMultigraph.ofArcMult (restrictArcMult m)).outdeg i : ℝ)) *
        (∏ e ∈ H.edgeFinset, (edgeHalfArcSum (restrictArcMult m) e) ^ (k - 2)) := by
  classical
  set mStar := restrictArcMult m
  have hlift : liftArcMult H k mStar = m := liftArcMult_restrictArcMult hk hm
  obtain ⟨hsupp, heven⟩ := restrictArcMult_supp_and_even hk hm
  have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k)]; norm_num
  rw [prod_powerVert H k]
  have hinl : (∏ i : W, ((DirectedMultigraph.ofArcMult m).outdeg (Sum.inl i) : ℝ)) =
      ((k - 1 : ℝ) ^ Fintype.card W) *
        ∏ i : W, ((DirectedMultigraph.ofArcMult mStar).outdeg i : ℝ) := by
    have hterm : ∀ i : W, ((DirectedMultigraph.ofArcMult m).outdeg (Sum.inl i) : ℝ) =
        ((k : ℝ) - 1) * ((DirectedMultigraph.ofArcMult mStar).outdeg i : ℝ) := fun i ↦ by
      rw [DirectedMultigraph.outdeg_ofArcMult, DirectedMultigraph.outdeg_ofArcMult]
      conv_lhs => rw [← hlift]
      rw [sum_out_liftArcMult_inl hk hsupp i, Nat.cast_mul, hk1]
    simp_rw [hterm]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  have hinr : (∏ p : H.edgeSet × Fin (k - 2),
      ((DirectedMultigraph.ofArcMult m).outdeg (Sum.inr p) : ℝ)) =
      ((k - 1 : ℝ) ^ (#H.edgeFinset * (k - 2))) *
        ∏ e ∈ H.edgeFinset, (edgeHalfArcSum mStar e) ^ (k - 2) := by
    rw [Fintype.prod_prod_type]
    have hterm : ∀ (e : H.edgeSet) (t : Fin (k - 2)),
        ((DirectedMultigraph.ofArcMult m).outdeg (Sum.inr (e, t)) : ℝ) =
          ((k : ℝ) - 1) * edgeHalfArcSum mStar e.1 := fun ⟨e, he⟩ t ↦ by
      induction e using Sym2.ind with
      | _ a b =>
        have hab : H.Adj a b := H.mem_edgeSet.mp he
        obtain ⟨r, hr⟩ := heven a b hab
        rw [DirectedMultigraph.outdeg_ofArcMult]
        conv_lhs => rw [← hlift]
        rw [sum_out_liftArcMult_inr hk mStar hab t, Nat.cast_mul, hk1, edgeHalfArcSum_mk]
        congr 1
        have htwo : 2 * ((mStar a b + mStar b a) / 2) = mStar a b + mStar b a := by
          dsimp only [mStar] at *
          omega
        have hcast : (2 : ℝ) * (((mStar a b + mStar b a) / 2 : ℕ) : ℝ) =
            (mStar a b : ℝ) + (mStar b a : ℝ) := by exact_mod_cast htwo
        linarith
    simp_rw [hterm]
    have dinner : ∀ e : H.edgeSet,
        (∏ _t : Fin (k - 2), ((k : ℝ) - 1) * edgeHalfArcSum mStar e.1) =
          ((k : ℝ) - 1) ^ (k - 2) * (edgeHalfArcSum mStar e.1) ^ (k - 2) := fun _ ↦ by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow]
    simp_rw [dinner]
    rw [Finset.prod_mul_distrib, Finset.prod_const]
    have hcardE : (Finset.univ : Finset H.edgeSet).card = #H.edgeFinset := by
      rw [Finset.card_univ, ← Set.toFinset_card]; rfl
    have hprodE : (∏ e : H.edgeSet, (edgeHalfArcSum mStar e.1) ^ (k - 2)) =
        ∏ e ∈ H.edgeFinset, (edgeHalfArcSum mStar e) ^ (k - 2) := by
      refine Finset.prod_bij (fun e _ ↦ e.1)
        (fun e _ ↦ H.mem_edgeFinset.mpr e.2)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun e he ↦ ⟨⟨e, H.mem_edgeFinset.mp he⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hcardE, hprodE, ← pow_mul, mul_comm (k - 2) #H.edgeFinset]
  rw [hinl, hinr, pow_add]
  ring

/-- Lemma 4.7 (`sp21feb.tex`:595–600, Eq. (4.8)): for any connected graph `H` with
at least one edge, `3 ≤ k`, and `1 ≤ ℓ`, the `(ℓ * k)`-th spectral moment coefficient of `H^{(k)}`
equals `powerMomentWeight |V(H)| |E(H)| k * p_{2ℓ}(H)`. -/
theorem hypergraphMomentCoeff_powerHypergraph_eq {W : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hconn : H.Connected) (hedge : 1 ≤ #H.edgeFinset)
    {k ℓ : ℕ} (hk : 3 ≤ k) (hℓ : 1 ≤ ℓ) :
    hypergraphMomentCoeff (powerHypergraph H k) k (ℓ * k) =
      powerMomentWeight (Fintype.card W) #H.edgeFinset k *
        (coveringParityClosedWalkCount H (2 * ℓ) : ℝ) := by
  classical
  have hneW : Nonempty W := hconn.nonempty
  have : Nonempty (PowerVert H k) := ⟨Sum.inl (Classical.choice hneW)⟩
  have hedge_ne : H.edgeSet.Nonempty := by
    obtain ⟨e, he⟩ := Finset.card_pos.mp hedge
    exact ⟨e, H.mem_edgeFinset.mp he⟩
  have hW_pos : 1 ≤ Fintype.card W := Fintype.card_pos
  have hk1_ne : ((k : ℝ) - 1) ≠ 0 := by
    have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hfact_ne : (((k - 1).factorial : ℝ) ^ (ℓ * k)) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  rw [hypergraphMomentCoeff_eq_sum_eulerianArcMults (by omega : 2 ≤ k)
    (powerHypergraph_vertex_covered hconn hedge_ne k), Finset.mul_sum,
    ← powerEulerianArcMults_def H k (ℓ * k)]
  have hterm : ∀ m ∈ powerEulerianArcMults H k (ℓ * k),
      (((ℓ * k : ℕ) : ℝ) * ((k : ℝ) - 1) * (((k - 1).factorial : ℝ) ^ (ℓ * k))⁻¹ *
        (((#(rootedFamiliesWithArcMult (powerHypergraph H k) k (ℓ * k) m) : ℝ) *
          ((DirectedMultigraph.ofArcMult m).spanningTreeCount : ℝ)) /
          (∏ x : PowerVert H k, ((DirectedMultigraph.ofArcMult m).outdeg x : ℝ)))) =
        powerMomentWeight (Fintype.card W) #H.edgeFinset k *
          (((2 * ℓ : ℝ) /
            ((DirectedMultigraph.ofArcMult (restrictArcMult m)).arcMultFactorialProd : ℝ)) *
            (∏ i : W,
              (((DirectedMultigraph.ofArcMult (restrictArcMult m)).outdeg i - 1).factorial : ℝ)) *
            ((DirectedMultigraph.ofArcMult (restrictArcMult m)).spanningTreeCount : ℝ)) := by
    intro m hm
    rw [card_rootedFamiliesWithArcMult_powerEulerian hk hm,
      spanningTreeCount_ofArcMult_powerEulerian hk hm,
      prod_outdeg_powerEulerian hk hm]
    set mStar := restrictArcMult m
    have hc_prod_ne : (∏ e ∈ H.edgeFinset, (edgeHalfArcSum mStar e) ^ (k - 2)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun e he ↦ pow_ne_zero _ ?_
      induction e using Sym2.ind with
      | _ a b =>
        have hab : H.Adj a b := H.mem_edgeFinset.mp he
        have hcore := powerEulerian_core_arcMult hk hm hab ⟨0, by omega⟩
        rw [edgeHalfArcSum_mk]
        have hpos : 0 < mStar a b + mStar b a := by
          simp only [mStar, restrictArcMult_apply] at hcore ⊢; omega
        have hposR : (0 : ℝ) < (mStar a b : ℝ) + (mStar b a : ℝ) := by exact_mod_cast hpos
        linarith
    have hout_pos : ∀ i : W, 0 < (DirectedMultigraph.ofArcMult mStar).outdeg i :=
      outdeg_restrictArcMult_pos_of_mem_powerEulerianArcMults hconn hedge_ne hk hm
    have hout_ne : (∏ i : W, ((DirectedMultigraph.ofArcMult mStar).outdeg i : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (hout_pos i).ne'
    have hout_fact : (∏ i : W, (((DirectedMultigraph.ofArcMult mStar).outdeg i).factorial : ℝ)) =
        (∏ i : W, ((DirectedMultigraph.ofArcMult mStar).outdeg i : ℝ)) *
          ∏ i : W, (((DirectedMultigraph.ofArcMult mStar).outdeg i - 1).factorial : ℝ) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hpred := Nat.mul_factorial_pred (hout_pos i).ne'
      exact_mod_cast hpred.symm
    have harc_ne : ((DirectedMultigraph.ofArcMult mStar).arcMultFactorialProd : ℝ) ≠ 0 := by
      exact_mod_cast (DirectedMultigraph.arcMultFactorialProd_pos _).ne'
    have hk1_pow : ((k : ℝ) - 1) ^ (Fintype.card W + #H.edgeFinset * (k - 2)) =
        ((k : ℝ) - 1) * ((k : ℝ) - 1) ^ (Fintype.card W + #H.edgeFinset * (k - 2) - 1) := by
      rw [← pow_succ', show Fintype.card W + #H.edgeFinset * (k - 2) - 1 + 1 =
        Fintype.card W + #H.edgeFinset * (k - 2) by omega]
    have h2_zpow : (2 : ℝ) ^ ((#H.edgeFinset : ℤ) - (Fintype.card W : ℤ) + 1) =
        2 * (2 : ℝ) ^ ((#H.edgeFinset : ℤ) - (Fintype.card W : ℤ)) := by
      rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0), mul_comm]
    have hk_zpow : (k : ℝ) * (k : ℝ) ^ (#H.edgeFinset * (k - 3) + Fintype.card W - 1) =
        (k : ℝ) ^ ((#H.edgeFinset : ℤ) * ((k : ℤ) - 3) + (Fintype.card W : ℤ)) := by
      rw [← pow_succ', show #H.edgeFinset * (k - 3) + Fintype.card W - 1 + 1 =
        #H.edgeFinset * (k - 3) + Fintype.card W by omega, ← zpow_natCast]
      congr 1
      have hk3 : ((k - 3 : ℕ) : ℤ) = (k : ℤ) - 3 := Int.ofNat_sub hk
      push_cast [hk3]
      ring
    have hk1_pow_ne : ((k : ℝ) - 1) ^ (Fintype.card W + #H.edgeFinset * (k - 2) - 1) ≠ 0 :=
      pow_ne_zero _ hk1_ne
    rw [hout_fact, hk1_pow, h2_zpow, powerMomentWeight_def, ← hk_zpow, Nat.cast_mul]
    field_simp [hfact_ne, harc_ne, hk1_ne, hk1_pow_ne, hout_ne, hc_prod_ne]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  congr 1
  rw [coveringParityClosedWalkCount_eq_sum_baseEulerianArcMults hconn hedge hk hℓ]
  refine Finset.sum_bij (fun m _ ↦ restrictArcMult m)
    (fun m hm ↦ (mem_baseEulerianArcMults_iff H k (ℓ * k) _).mpr ⟨m, hm, rfl⟩)
    (fun _ hm₁ _ hm₂ h ↦ restrictArcMult_injOn_powerEulerianArcMults hk hm₁ hm₂ h)
    (fun mStar hmStar ↦
      let ⟨m, hm, heq⟩ := (mem_baseEulerianArcMults_iff H k (ℓ * k) mStar).mp hmStar
      ⟨m, hm, heq⟩)
    (fun _ _ ↦ rfl)

/-- Motif-level form of Lemma 4.7: for every `M : GraphMotif G m`,
`3 ≤ k`, and `1 ≤ ℓ`, `c_{ℓk}(M^{(k)}) = powerMomentWeight |V(M)| |E(M)| k * p_{2ℓ}(M)`. -/
theorem motifHypergraphMomentCoeff_eq {V : Type*} [Fintype V] {G : SimpleGraph V} {m : ℕ}
    (M : GraphMotif G m) {k ℓ : ℕ} (hk : 3 ≤ k) (hℓ : 1 ≤ ℓ) :
    motifHypergraphMomentCoeff M k (ℓ * k) =
      powerMomentWeight (motifVertCard M) (motifEdgeCard M) k *
        (motifCoveringParityWalkCount M (2 * ℓ) : ℝ) := by
  refine Quotient.inductionOn M fun H ↦ ?_
  classical
  let _ : Fintype H.1.1.verts := Fintype.ofFinite _
  rw [motifHypergraphMomentCoeff_mk, motifVertCard_mk, motifEdgeCard_mk,
    motifCoveringParityWalkCount_mk]
  have hv : Nat.card H.1.1.verts = Fintype.card H.1.1.verts := Nat.card_eq_fintype_card
  have he : Nat.card H.1.1.coe.edgeSet = #H.1.1.coe.edgeFinset := by
    simp only [SimpleGraph.edgeFinset, Set.toFinset_card, Nat.card_eq_fintype_card]
  rw [hv, he]
  exact hypergraphMomentCoeff_powerHypergraph_eq H.1.2.1
    (ConnectedEdgeSubgraph.edgeFinset_nonempty H.1) hk hℓ

/-- Lemma 4.6: for any tree `T : SimpleGraph W`, `3 ≤ k`,
and `1 ≤ ℓ`, the `(ℓ * k)`-th spectral moment coefficient of `T^{(k)}` reduces to the covering
closed walk count `c_{2ℓ}(T)` via
`c_{ℓk}(T^{(k)}) = (k^(|E|(k - 2) + 1) / (2 * (k - 1)^(|V| + |E|(k - 2) - 1))) * c_{2ℓ}(T)`. -/
theorem hypergraphMomentCoeff_powerHypergraph_tree {W : Type*} [Fintype W]
    {T : SimpleGraph W} [DecidableRel T.Adj] (hT : T.IsTree) {k ℓ : ℕ} (hk : 3 ≤ k) (hℓ : 1 ≤ ℓ) :
    hypergraphMomentCoeff (powerHypergraph T k) k (ℓ * k) =
      ((k : ℝ) ^ (#T.edgeFinset * (k - 2) + 1) /
        (2 * ((k - 1 : ℝ) ^ (Fintype.card W + #T.edgeFinset * (k - 2) - 1)))) *
        (coveringClosedWalkCount T (2 * ℓ) : ℝ) := by
  obtain ⟨hconn, hcard_tree⟩ := SimpleGraph.isTree_iff_connected_and_card.mp hT
  have hneW : Nonempty W := hconn.nonempty
  have hW_pos : 1 ≤ Fintype.card W := Fintype.card_pos
  have hedge_card : #T.edgeFinset + 1 = Fintype.card W := by
    simpa [SimpleGraph.edgeFinset, Set.toFinset_card, Nat.card_eq_fintype_card] using hcard_tree
  by_cases hedge : 1 ≤ #T.edgeFinset
  · rw [hypergraphMomentCoeff_powerHypergraph_eq hconn hedge hk hℓ,
      coveringParityClosedWalkCount_eq_coveringClosedWalkCount_of_isAcyclic hT.isAcyclic (2 * ℓ)]
    have he_eq : #T.edgeFinset = Fintype.card W - 1 := by omega
    rw [he_eq, powerMomentWeight_tree hW_pos hk]
  · have he0 : #T.edgeFinset = 0 := by omega
    have hcov0 : coveringClosedWalkCount T (2 * ℓ) = 0 := by
      classical
      rw [coveringClosedWalkCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro w _ _
      let t₀ : Fin (2 * ℓ) := ⟨0, by omega⟩
      have hadj : T.Adj (w.1 t₀.castSucc) (w.1 t₀.succ) := w.2.2 t₀
      have hpos : 0 < #T.edgeFinset :=
        Finset.card_pos.mpr ⟨s(w.1 t₀.castSucc, w.1 t₀.succ),
          T.mem_edgeFinset.mpr (T.mem_edgeSet.mpr hadj)⟩
      omega
    have hfam0 : coveringRootedFamilies (powerHypergraph T k) k (ℓ * k) = ∅ := by
      classical
      rw [Finset.eq_empty_iff_forall_notMem]
      intro L hL
      have hcov := (isCoveringRootedFamily_iff _ _ _ L).mp
        ((mem_coveringRootedFamilies_iff _ _ _ L).mp hL)
      have hsum_pos : 0 < ∑ r : PowerVert T k, (L.1 r).length := by
        rw [L.2]; exact Nat.mul_pos hℓ (by omega)
      obtain ⟨r, _, hr_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_pos.ne'
      obtain ⟨tail, htail⟩ := List.exists_mem_of_length_pos (Nat.pos_of_ne_zero hr_ne)
      obtain ⟨e, _⟩ := (mem_edgeSet_powerHypergraph_iff T k _).mp (hcov.1 r tail htail)
      have hpos : 0 < #T.edgeFinset := Finset.card_pos.mpr ⟨e.1, T.mem_edgeFinset.mpr e.2⟩
      omega
    rw [hypergraphMomentCoeff_def, hfam0, hcov0]
    simp

/-- Proposition 4.8: for any nonempty finite graph `G`, `3 ≤ k`, and positive
moment order `1 ≤ d`, the `d`-th spectral moment `S_d(G^{(k)})` coincides with the motif-weighted
parity-closed walk formula `𝒮_d(k)`. -/
theorem powerSpectralMoment_eq_powerMomentFormula {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k d : ℕ} (hk : 3 ≤ k) (hd : 1 ≤ d) :
    powerSpectralMoment G k d = (powerMomentFormula G k d : ℂ) := by
  by_cases hdvd : k ∣ d
  · obtain ⟨ℓ, rfl⟩ := hdvd
    have hℓ_pos : 1 ≤ ℓ := by
      by_contra h0
      have hℓ0 : ℓ = 0 := by omega
      subst hℓ0
      omega
    have hmul_comm : k * ℓ = ℓ * k := mul_comm k ℓ
    rw [hmul_comm, powerSpectralMoment_eq_sum_graphMotif G hk hℓ_pos,
      powerMomentFormula_of_dvd G (dvd_mul_left k ℓ),
      Nat.mul_div_cancel ℓ (by omega : 0 < k), card_powerVert G k]
    have hk1 : ((k - 1 : ℕ) : ℂ) = (k : ℂ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k)]; norm_num
    have hk1R : (((k : ℝ) - 1 : ℝ) : ℂ) = (k : ℂ) - 1 := by push_cast; ring
    push_cast
    rw [← hk1R]
    congr 1
    refine Finset.sum_congr rfl fun M _ ↦ ?_
    rw [motifHypergraphMomentCoeff_eq M hk hℓ_pos]
    push_cast
    ring
  · rw [powerSpectralMoment_eq_zero_of_not_dvd G hk hd hdvd,
      powerMomentFormula_of_not_dvd G hdvd, Complex.ofReal_zero]

/-- Sharpness of `1 ≤ d` in Proposition 4.8: at `d = 0` (`2 ≤ k`, nonempty `V`),
`powerSpectralMoment G k 0 = deg(φ_{G^{(k)}}) ≠ 0 = powerMomentFormula G k 0`. -/
theorem powerSpectralMoment_zero_ne_powerMomentFormula {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k) :
    powerSpectralMoment G k 0 ≠ (powerMomentFormula G k 0 : ℂ) := by
  classical
  have : Nonempty (PowerVert G k) := ⟨Sum.inl (Classical.arbitrary V)⟩
  have hm0 : ((powerAdjTensorC G k).charpoly.roots.map (· ^ 0)).sum =
      (Multiset.card (powerAdjTensorC G k).charpoly.roots : ℂ) := by simp
  rw [powerSpectralMoment_eq_spectralMoment, Hypermatrix.spectralMoment_def, hm0,
    Hypermatrix.card_roots_charpoly hk (powerAdjTensorC G k),
    powerMomentFormula_of_dvd G (dvd_zero k), Nat.zero_div]
  have hemp : IsEmpty (GraphMotif G 0) :=
    ⟨fun M ↦ by have h1 := one_le_motifEdgeCard M; have h0 := motifEdgeCard_le M; omega⟩
  rw [Fintype.sum_empty, mul_zero, Complex.ofReal_zero]
  have hpos : 0 < Fintype.card (PowerVert G k) * (k - 1) ^ (Fintype.card (PowerVert G k) - 1) :=
    Nat.mul_pos Fintype.card_pos (Nat.pow_pos (by omega))
  exact Nat.cast_ne_zero.mpr hpos.ne'

end Papers.arxiv_2302_10496
