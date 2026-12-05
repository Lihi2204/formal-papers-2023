module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aida Abiad, Robin Simoens, Sjanne
   Zeijlemaker, "On the diameter and zero forcing number of some graph classes in the Johnson,
   Grassmann and Hamming association scheme", arXiv:2302.07757,
   https://arxiv.org/abs/2302.07757. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_07757.Defs
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Girth

import PaperLib.Algebra.Order.FloorDiv
import Mathlib.Data.Finset.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Diameter and Girth of Generalized Grassmann Graphs

Formalization of Section 3 of `arXiv:2302.07757`:
1. `exists_subspace_disjoint_of_card_le`: Bose–Burton (1966) subspace
   avoidance lemma.
2. `diam_genGrassmannGraph`: exact diameter of $J_{q,S}(n, k)$ when
   $n \ge 2k$ and $S$ is a proper nonempty subset of $\{0, \dots, k - 1\}$.
3. `genGrassmannGraphDualIso` and `diam_genGrassmannGraph_general`:
   orthogonal complement duality isomorphism and general diameter formula for $n \ge 2k - \max S$,
   together with concrete `ZMod 2` counterexamples (`diam_genGrassmannGraph_errata_complete`,
   `diam_genGrassmannGraph_errata_shift`) showing the necessity of the interval hypotheses when
   $n < 2k$.
4. `girth_genGrassmannGraph`: girth $3$ whenever $S \neq \emptyset$
   and $n \ge 2k - \max S$, together with the acyclic counterexample
   `girth_genGrassmannGraph_errata_acyclic` when $n < 2k - \max S$.

## Source correspondence

- `main.tex`, Section 3 (, lines 336–471).

## Formalization Notes

See `README.md#formalization-notes` for the interval/properness hypotheses needed in
 when $n < 2k$ and the connectivity bound $n \ge 2k - \max S$ in
.
-/

public section

namespace Papers.arxiv_2302_07757

open SimpleGraph

/-! ### 1. Bose–Burton Subspace Disjointness Lemma -/

section SparseLemma

private lemma exists_subspace_disjoint_of_card_le_aux {F : Type*} [Field F] [Fintype F]
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V] {k m : ℕ}
    (hkm : k + m ≤ Module.finrank F V) (ℱ : Finset (Submodule F V))
    (hdim : ∀ U ∈ ℱ, Module.finrank F U = k)
    (hcard : ℱ.card ≤ Fintype.card F ^ (Module.finrank F V - k - m + 1)) :
    ∃ W : Submodule F V, Module.finrank F W = m ∧ ∀ U ∈ ℱ, Disjoint W U := by
  classical
  let q := Fintype.card F
  let n := Module.finrank F V
  have hq : 1 < q := Fintype.one_lt_card
  have hfinV : Finite V :=
    Finite.of_equiv _ (Module.finBasis F V).equivFun.toEquiv.symm
  let : Fintype V := Fintype.ofFinite V
  have card_sub : ∀ S : Submodule F V,
      (Finset.univ.filter (fun x : V ↦ x ∈ S)).card = q ^ Module.finrank F S := by
    intro S
    rw [← Fintype.card_subtype (fun x : V ↦ x ∈ S)]
    exact Module.card_eq_pow_finrank
  have step : ∀ j ≤ m, ∃ W : Submodule F V, Module.finrank F W = j ∧ ∀ U ∈ ℱ, Disjoint W U := by
    intro j
    induction j with
    | zero => exact fun _ ↦ ⟨⊥, finrank_bot F V, fun _ _ ↦ disjoint_bot_left⟩
    | succ j ih =>
      intro hj
      obtain ⟨Wj, hWj_dim, hWj_disj⟩ := ih (Nat.le_of_succ_le hj)
      let WjFin : Finset V := Finset.univ.filter (fun x : V ↦ x ∈ Wj)
      let bad : Finset V :=
        WjFin ∪ ℱ.biUnion (fun U ↦ Finset.univ.filter (fun x : V ↦ x ∈ Wj ⊔ U) \ WjFin)
      have hWjFin_card : WjFin.card = q ^ j := by simpa [WjFin, hWj_dim] using card_sub Wj
      have hdiff_card : ∀ U ∈ ℱ,
          (Finset.univ.filter (fun x : V ↦ x ∈ Wj ⊔ U) \ WjFin).card = q ^ (k + j) - q ^ j := by
        intro U hU
        have hsub : WjFin ⊆ Finset.univ.filter (fun x : V ↦ x ∈ Wj ⊔ U) := fun x hx ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, WjFin] at hx ⊢
          exact Submodule.mem_sup_left hx
        rw [Finset.card_sdiff_of_subset hsub, card_sub (Wj ⊔ U), hWjFin_card]
        have hsup_dim : Module.finrank F ↥(Wj ⊔ U) = k + j := by
          have hmod := Submodule.finrank_sup_add_finrank_inf_eq Wj U
          rw [(hWj_disj U hU).eq_bot, finrank_bot, add_zero, hWj_dim, hdim U hU] at hmod
          omega
        rw [hsup_dim]
      have hbad_le : bad.card ≤ q ^ j + ℱ.card * (q ^ (k + j) - q ^ j) := by
        refine (Finset.card_union_le _ _).trans ?_
        rw [hWjFin_card]
        gcongr
        exact Finset.card_biUnion_le_card_mul _ _ _ fun U hU ↦ (hdiff_card U hU).le
      have ha_le : ℱ.card ≤ q ^ (n - k - j) :=
        hcard.trans (Nat.pow_le_pow_right (by omega) (by omega))
      have hmul_eq : q ^ (n - k - j) * (q ^ (k + j) - q ^ j) = q ^ n - q ^ (n - k) := by
        rw [Nat.mul_sub, ← pow_add, ← pow_add,
          show n - k - j + (k + j) = n by omega, show n - k - j + j = n - k by omega]
      have hq_j_lt : q ^ j < q ^ (n - k) := Nat.pow_lt_pow_right hq (by omega)
      have hbad_lt : bad.card < (Finset.univ : Finset V).card := by
        rw [Finset.card_univ (α := V), Module.card_eq_pow_finrank (K := F) (V := V)]
        have h1 : ℱ.card * (q ^ (k + j) - q ^ j) ≤ q ^ (n - k - j) * (q ^ (k + j) - q ^ j) :=
          Nat.mul_le_mul_right _ ha_le
        rw [hmul_eq] at h1
        have h2 : q ^ (n - k) ≤ q ^ n := Nat.pow_le_pow_right (by omega) (Nat.sub_le n k)
        change bad.card < q ^ n
        omega
      obtain ⟨x, -, hx_not_bad⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_lt
      have hx_not_Wj : x ∉ Wj := fun hx ↦ hx_not_bad <| Finset.mem_union_left _ <| by
        simp [WjFin, hx]
      refine ⟨Wj ⊔ F ∙ x, ?_, fun U hU ↦ ?_⟩
      · rw [Submodule.finrank_sup_span_singleton hx_not_Wj, hWj_dim]
      · have hx_not_sup : x ∉ Wj ⊔ U := fun hx ↦ hx_not_bad <| Finset.mem_union_right _ <| by
          refine Finset.mem_biUnion.mpr ⟨U, hU, Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩
          · simp [hx]
          · simp [WjFin, hx_not_Wj]
        rw [disjoint_iff, Submodule.sup_span_singleton_inf_eq_of_notMem_sup hx_not_sup]
        exact (hWj_disj U hU).eq_bot
  exact step m le_rfl

/-- **Bose–Burton lemma**: over a finite field `F` of order `q`, if
`k + m ≤ n` and `ℱ` is a collection of at most `q ^ (n - k - m + 1)` subspaces of `Fin n → F`
each of dimension `k`, then there exists an `m`-dimensional subspace disjoint from every
subspace in `ℱ`. -/
theorem exists_subspace_disjoint_of_card_le {F : Type*} [Field F] [Fintype F]
    {n k m : ℕ} (hkm : k + m ≤ n) (ℱ : Finset (Submodule F (Fin n → F)))
    (hdim : ∀ U ∈ ℱ, Module.finrank F U = k)
    (hcard : ℱ.card ≤ Fintype.card F ^ (n - k - m + 1)) :
    ∃ W : Submodule F (Fin n → F), Module.finrank F W = m ∧ ∀ U ∈ ℱ, Disjoint W U := by
  have hkm' : k + m ≤ Module.finrank F (Fin n → F) := by simpa [Module.finrank_fin_fun] using hkm
  have hcard' : ℱ.card ≤ Fintype.card F ^ (Module.finrank F (Fin n → F) - k - m + 1) := by
    simpa [Module.finrank_fin_fun] using hcard
  exact exists_subspace_disjoint_of_card_le_aux hkm' ℱ hdim hcard'

end SparseLemma

/-! ### 2. Diameter of Generalized Grassmann Graphs -/

section Diameter

private lemma finrank_map_mkQ_of_le {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {π A : Submodule F V} (hπA : π ≤ A) :
    Module.finrank F ↥(A.map π.mkQ) = Module.finrank F A - Module.finrank F π := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (π.mkQ.domRestrict A)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, Submodule.ker_mkQ] at h1
  have hker : Module.finrank F ↥(Submodule.comap A.subtype π) = Module.finrank F π := by
    rw [← Submodule.finrank_map_subtype_eq A (π.comap A.subtype), Submodule.map_comap_subtype,
      inf_eq_right.mpr hπA]
  omega

private lemma comap_mkQ_inf {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {π A B : Submodule F V} (hπA : π ≤ A) (hπB : π ≤ B) :
    (A.map π.mkQ ⊓ B.map π.mkQ).comap π.mkQ = A ⊓ B := by
  rw [Submodule.comap_inf, Submodule.comap_map_mkQ, Submodule.comap_map_mkQ,
    sup_eq_right.mpr hπA, sup_eq_right.mpr hπB]

private lemma exists_kSpace_inter_eq_of_le {F : Type*} [Field F] [Finite F]
    {n k s : ℕ} (h2k : 2 * k ≤ n) (hsk : s ≤ k)
    {v w : Submodule F (Fin n → F)} (hv : Module.finrank F v = k) (hw : Module.finrank F w = k)
    (ht : s ≤ Module.finrank F ↥(v ⊓ w)) :
    ∃ u : Submodule F (Fin n → F), Module.finrank F u = k ∧
      Module.finrank F ↥(v ⊓ u) = s ∧ Module.finrank F ↥(w ⊓ u) = s := by
  let : Fintype F := Fintype.ofFinite F
  by_cases hsk_eq : s = k
  · subst s
    have hvw_dim : Module.finrank F ↥(v ⊓ w) = k :=
      le_antisymm ((Submodule.finrank_mono inf_le_left).trans_eq hv) ht
    have hvw_eq : v = w :=
      (Submodule.eq_of_le_of_finrank_eq inf_le_left (hvw_dim.trans hv.symm)).symm.trans
        (Submodule.eq_of_le_of_finrank_eq inf_le_right (hvw_dim.trans hw.symm))
    subst hvw_eq
    exact ⟨v, hv, by rw [inf_idem, hv], by rw [inf_idem, hv]⟩
  obtain ⟨π, hπ_le, hπ_dim⟩ := Submodule.exists_le_and_finrank_eq (v ⊓ w) (h := s) ht
  have hπv : π ≤ v := hπ_le.trans inf_le_left
  have hπw : π ≤ w := hπ_le.trans inf_le_right
  let Q := (Fin n → F) ⧸ π
  let vQ : Submodule F Q := v.map π.mkQ
  let wQ : Submodule F Q := w.map π.mkQ
  have hdimQ : Module.finrank F Q = n - s := by
    rw [Submodule.finrank_quotient, Module.finrank_fin_fun, hπ_dim]
  have hvQ_dim : Module.finrank F vQ = k - s := by rw [finrank_map_mkQ_of_le hπv, hv, hπ_dim]
  have hwQ_dim : Module.finrank F wQ = k - s := by rw [finrank_map_mkQ_of_le hπw, hw, hπ_dim]
  have hkm : (k - s) + (k - s) ≤ Module.finrank F Q := by omega
  let ℱ : Finset (Submodule F Q) := {vQ, wQ}
  have hℱ_dim : ∀ U ∈ ℱ, Module.finrank F U = k - s := by
    intro U hU
    simp only [ℱ, Finset.mem_insert, Finset.mem_singleton] at hU
    rcases hU with rfl | rfl <;> assumption
  have hℱ_card : ℱ.card ≤ Fintype.card F ^ (Module.finrank F Q - (k - s) - (k - s) + 1) := by
    have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
    have hpow : Fintype.card F ≤ Fintype.card F ^ (Module.finrank F Q - (k - s) - (k - s) + 1) :=
      le_self_pow₀ (by omega) (by omega)
    exact Finset.card_le_two.trans (hq2.trans hpow)
  obtain ⟨uQ, huQ_dim, huQ_disj⟩ :=
    exists_subspace_disjoint_of_card_le_aux hkm ℱ hℱ_dim hℱ_card
  let u : Submodule F (Fin n → F) := uQ.comap π.mkQ
  have hmap_u : u.map π.mkQ = uQ := Submodule.map_comap_eq_of_surjective π.mkQ_surjective uQ
  have hπu : π ≤ u := fun x hx ↦ by
    change Submodule.Quotient.mk x ∈ uQ
    rw [(Submodule.Quotient.mk_eq_zero π).mpr hx]
    exact uQ.zero_mem
  have hu_dim : Module.finrank F u = k := by
    have h := finrank_map_mkQ_of_le hπu
    rw [hmap_u, huQ_dim, hπ_dim] at h
    have hπu_le : s ≤ Module.finrank F u := hπ_dim ▸ Submodule.finrank_mono hπu
    omega
  refine ⟨u, hu_dim, ?_, ?_⟩
  · have hdisj : Disjoint uQ vQ := huQ_disj vQ (Finset.mem_insert_self _ _)
    rw [← comap_mkQ_inf hπv hπu, hmap_u, inf_comm, hdisj.eq_bot, Submodule.comap_bot,
      Submodule.ker_mkQ, hπ_dim]
  · have hdisj : Disjoint uQ wQ :=
      huQ_disj wQ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    rw [← comap_mkQ_inf hπw hπu, hmap_u, inf_comm, hdisj.eq_bot, Submodule.comap_bot,
      Submodule.ker_mkQ, hπ_dim]

private lemma exists_kSpace_inter_eq_of_add_ge {F : Type*} [Field F] [Finite F]
    {n k s : ℕ} (h2k : 2 * k ≤ n) (hsk : s ≤ k)
    {v w : Submodule F (Fin n → F)} (hv : Module.finrank F v = k) (hw : Module.finrank F w = k)
    (hkt : 2 * s ≤ k + Module.finrank F ↥(v ⊓ w)) :
    ∃ u : Submodule F (Fin n → F), Module.finrank F u = k ∧
      Module.finrank F ↥(v ⊓ u) = s ∧ Module.finrank F ↥(w ⊓ u) = s := by
  let : Fintype F := Fintype.ofFinite F
  let t := Module.finrank F ↥(v ⊓ w)
  by_cases hts : s ≤ t
  · exact exists_kSpace_inter_eq_of_le h2k hsk hv hw hts
  have hts_lt : t < s := lt_of_not_ge hts
  let I₁ := (v ⊓ w).comap v.subtype
  have hI₁_dim : Module.finrank F I₁ = t :=
    (Submodule.comapSubtypeEquivOfLe (inf_le_left : v ⊓ w ≤ v)).finrank_eq
  obtain ⟨π₀, hπ₀_dim, hπ₀_inf⟩ := Submodule.exists_finrank_eq_add_and_inf_eq I₁ I₁ le_rfl
    (by rw [hv, hI₁_dim]; omega : s - t ≤ Module.finrank F v - Module.finrank F I₁)
  let π : Submodule F (Fin n → F) := π₀.map v.subtype
  have hπv : π ≤ v := Submodule.map_subtype_le v π₀
  have hπ_dim : Module.finrank F π = s := by
    rw [Submodule.finrank_map_subtype_eq, hπ₀_dim, hI₁_dim]; omega
  have hvw_le_π : v ⊓ w ≤ π := by
    have hm := Submodule.map_mono (f := v.subtype)
      (hπ₀_inf ▸ (inf_le_left : π₀ ⊓ I₁ ≤ π₀) : I₁ ≤ π₀)
    rwa [Submodule.map_comap_subtype, inf_eq_right.mpr inf_le_left] at hm
  have hπ_inf_w : π ⊓ w = v ⊓ w :=
    le_antisymm (inf_le_inf_right w hπv) (le_inf hvw_le_π inf_le_right)
  let I₂ := (v ⊓ w).comap w.subtype
  have hI₂_dim : Module.finrank F I₂ = t :=
    (Submodule.comapSubtypeEquivOfLe (inf_le_right : v ⊓ w ≤ w)).finrank_eq
  obtain ⟨τ₀, hτ₀_dim, hτ₀_inf⟩ := Submodule.exists_finrank_eq_add_and_inf_eq I₂ I₂ le_rfl
    (by rw [hw, hI₂_dim]; omega : s - t ≤ Module.finrank F w - Module.finrank F I₂)
  let τ : Submodule F (Fin n → F) := τ₀.map w.subtype
  have hτw : τ ≤ w := Submodule.map_subtype_le w τ₀
  have hτ_dim : Module.finrank F τ = s := by
    rw [Submodule.finrank_map_subtype_eq, hτ₀_dim, hI₂_dim]; omega
  have hvw_le_τ : v ⊓ w ≤ τ := by
    have hm := Submodule.map_mono (f := w.subtype)
      (hτ₀_inf ▸ (inf_le_left : τ₀ ⊓ I₂ ≤ τ₀) : I₂ ≤ τ₀)
    rwa [Submodule.map_comap_subtype, inf_eq_right.mpr inf_le_right] at hm
  have hv_inf_τ : v ⊓ τ = v ⊓ w :=
    le_antisymm (inf_le_inf_left v hτw) (le_inf inf_le_left hvw_le_τ)
  have hπ_inf_τ : π ⊓ τ = v ⊓ w :=
    le_antisymm (le_trans (inf_le_inf_right τ hπv) hv_inf_τ.le) (le_inf hvw_le_π hvw_le_τ)
  let σ : Submodule F (Fin n → F) := π ⊔ τ
  have hσ_dim : Module.finrank F σ = 2 * s - t := by
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq π τ
    rw [hπ_inf_τ, hπ_dim, hτ_dim] at hmod
    change Module.finrank F ↥σ + t = s + s at hmod
    omega
  have hv_inf_σ : v ⊓ σ = π := by
    rw [inf_comm]; dsimp [σ]
    rw [sup_inf_assoc_of_le τ hπv, inf_comm τ v, hv_inf_τ, sup_eq_left.mpr hvw_le_π]
  have hw_inf_σ : w ⊓ σ = τ := by
    rw [inf_comm]; dsimp [σ]
    rw [sup_comm π τ, sup_inf_assoc_of_le π hτw, hπ_inf_w, sup_eq_left.mpr hvw_le_τ]
  by_cases hσk : 2 * s - t = k
  · exact ⟨σ, hσ_dim.trans hσk, hv_inf_σ ▸ hπ_dim, hw_inf_σ ▸ hτ_dim⟩
  have hσ_lt : 2 * s - t < k := by omega
  let Q := (Fin n → F) ⧸ σ
  let vQ : Submodule F Q := (v ⊔ σ).map σ.mkQ
  let wQ : Submodule F Q := (w ⊔ σ).map σ.mkQ
  have hdimQ : Module.finrank F Q = n - (2 * s - t) := by
    rw [Submodule.finrank_quotient, Module.finrank_fin_fun, hσ_dim]
  have hvσ_dim : Module.finrank F ↥(v ⊔ σ) = k + s - t := by
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq v σ
    rw [hv_inf_σ, hv, hπ_dim] at hmod; omega
  have hwσ_dim : Module.finrank F ↥(w ⊔ σ) = k + s - t := by
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq w σ
    rw [hw_inf_σ, hw, hτ_dim] at hmod; omega
  have hvQ_dim : Module.finrank F vQ = k - s := by
    rw [finrank_map_mkQ_of_le le_sup_right, hvσ_dim, hσ_dim]; omega
  have hwQ_dim : Module.finrank F wQ = k - s := by
    rw [finrank_map_mkQ_of_le le_sup_right, hwσ_dim, hσ_dim]; omega
  let m := k - (2 * s - t)
  have hkm : (k - s) + m ≤ Module.finrank F Q := by dsimp [m]; omega
  let ℱ : Finset (Submodule F Q) := {vQ, wQ}
  have hℱ_dim : ∀ U ∈ ℱ, Module.finrank F U = k - s := by
    intro U hU
    simp only [ℱ, Finset.mem_insert, Finset.mem_singleton] at hU
    rcases hU with rfl | rfl <;> assumption
  have hℱ_card : ℱ.card ≤ Fintype.card F ^ (Module.finrank F Q - (k - s) - m + 1) := by
    have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
    have hpow : Fintype.card F ≤ Fintype.card F ^ (Module.finrank F Q - (k - s) - m + 1) :=
      le_self_pow₀ (by omega) (by omega)
    exact Finset.card_le_two.trans (hq2.trans hpow)
  obtain ⟨uQ, huQ_dim, huQ_disj⟩ :=
    exists_subspace_disjoint_of_card_le_aux hkm ℱ hℱ_dim hℱ_card
  let u : Submodule F (Fin n → F) := uQ.comap σ.mkQ
  have hmap_u : u.map σ.mkQ = uQ := Submodule.map_comap_eq_of_surjective σ.mkQ_surjective uQ
  have hσu : σ ≤ u := fun x hx ↦ by
    change Submodule.Quotient.mk x ∈ uQ
    rw [(Submodule.Quotient.mk_eq_zero σ).mpr hx]
    exact uQ.zero_mem
  have hu_dim : Module.finrank F u = k := by
    have h := finrank_map_mkQ_of_le hσu
    rw [hmap_u, huQ_dim, hσ_dim] at h
    have hσu_le : 2 * s - t ≤ Module.finrank F u := hσ_dim ▸ Submodule.finrank_mono hσu
    omega
  refine ⟨u, hu_dim, ?_, ?_⟩
  · have hdisj : Disjoint uQ vQ := huQ_disj vQ (Finset.mem_insert_self _ _)
    have hvsu : (v ⊔ σ) ⊓ u = σ := by
      rw [← comap_mkQ_inf le_sup_right hσu, hmap_u, inf_comm, hdisj.eq_bot, Submodule.comap_bot,
        Submodule.ker_mkQ]
    have hinf_eq : v ⊓ u = π := le_antisymm
      (le_trans (le_inf inf_le_left ((inf_le_inf_right u le_sup_left).trans_eq hvsu)) hv_inf_σ.le)
      (le_inf hπv (le_trans le_sup_left hσu))
    rw [hinf_eq, hπ_dim]
  · have hdisj : Disjoint uQ wQ :=
      huQ_disj wQ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hwsu : (w ⊔ σ) ⊓ u = σ := by
      rw [← comap_mkQ_inf le_sup_right hσu, hmap_u, inf_comm, hdisj.eq_bot, Submodule.comap_bot,
        Submodule.ker_mkQ]
    have hinf_eq : w ⊓ u = τ := le_antisymm
      (le_trans (le_inf inf_le_left ((inf_le_inf_right u le_sup_left).trans_eq hwsu)) hw_inf_σ.le)
      (le_inf hτw (le_trans le_sup_right hσu))
    rw [hinf_eq, hτ_dim]

private lemma edist_le_two_of_add_ge {F : Type*} [Field F] [Finite F]
    {n k : ℕ} (h2k : 2 * k ≤ n) {S : Finset ℕ} (hS_ne : S.Nonempty) (hsk : S.min' hS_ne < k)
    (v w : {W : Submodule F (Fin n → F) // Module.finrank F W = k})
    (hkt : 2 * S.min' hS_ne ≤ k + Module.finrank F ↥(v.1 ⊓ w.1)) :
    (genGrassmannGraph F n k S).edist v w ≤ 2 := by
  let s := S.min' hS_ne
  obtain ⟨u0, hu0_dim, hvu_dim, hwu_dim⟩ :=
    exists_kSpace_inter_eq_of_add_ge h2k hsk.le v.2 w.2 hkt
  let u : {W : Submodule F (Fin n → F) // Module.finrank F W = k} := ⟨u0, hu0_dim⟩
  have hvu_ne : v ≠ u := fun heq ↦ by
    have heq' : v.1 = u.1 := congrArg Subtype.val heq
    rw [heq', inf_idem, u.2] at hvu_dim; omega
  have huw_ne : u ≠ w := fun heq ↦ by
    have heq' : u0 = w.1 := congrArg Subtype.val heq
    rw [heq', inf_idem, w.2] at hwu_dim; omega
  have hs_mem : s ∈ S := Finset.min'_mem S hS_ne
  have hvu_adj : (genGrassmannGraph F n k S).Adj v u := ⟨hvu_ne, hvu_dim ▸ hs_mem⟩
  have huw_adj : (genGrassmannGraph F n k S).Adj u w := by
    refine ⟨huw_ne, ?_⟩
    rw [inf_comm]
    exact hwu_dim ▸ hs_mem
  exact (Walk.cons hvu_adj (.cons huw_adj .nil)).edist_le

private lemma edist_le_two_of_le_inf {F : Type*} [Field F] [Finite F]
    {n k : ℕ} (h2k : 2 * k ≤ n) {S : Finset ℕ} (hS_ne : S.Nonempty) (hsk : S.min' hS_ne < k)
    (v w : {W : Submodule F (Fin n → F) // Module.finrank F W = k})
    (hts : S.min' hS_ne ≤ Module.finrank F ↥(v.1 ⊓ w.1)) :
    (genGrassmannGraph F n k S).edist v w ≤ 2 :=
  edist_le_two_of_add_ge h2k hS_ne hsk v w (by omega)

private noncomputable def swapIdxSet (t kt a : ℕ) :
    Finset (Fin t ⊕ Fin kt ⊕ Fin kt) :=
  Finset.disjSum Finset.univ
    (Finset.disjSum (Finset.univ.filter fun j : Fin kt ↦ a ≤ j.1)
      (Finset.univ.filter fun j : Fin kt ↦ j.1 < a))

private lemma swapIdxSet_card (t kt a : ℕ) :
    (swapIdxSet t kt a).card = t + kt := by
  classical
  have hcompl : (Finset.univ.filter fun j : Fin kt ↦ a ≤ j.1) =
      Finset.univ.filter (fun j : Fin kt ↦ ¬ j.1 < a) := by
    ext j; simp [not_lt]
  simp only [swapIdxSet, Finset.card_disjSum, Finset.card_univ, Fintype.card_fin]
  have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin kt)))
    (fun j : Fin kt ↦ j.1 < a)
  rw [Finset.card_univ, Fintype.card_fin] at hadd
  rw [hcompl]
  omega

private lemma card_fin_filter_lt (kt a : ℕ) (ha : a ≤ kt) :
    (Finset.univ.filter fun j : Fin kt ↦ j.1 < a).card = a := by
  classical
  let e : {j : Fin kt // j ∈ Finset.univ.filter fun j : Fin kt ↦ j.1 < a} ≃ Fin a :=
    { toFun := fun j ↦ ⟨j.1.1, (Finset.mem_filter.mp j.2).2⟩
      invFun := fun m ↦ ⟨⟨m.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, m.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_fin]

private lemma card_fin_filter_ge (kt b : ℕ) (hb : b ≤ kt) :
    (Finset.univ.filter fun j : Fin kt ↦ b ≤ j.1).card = kt - b := by
  classical
  let e : {j : Fin kt // j ∈ Finset.univ.filter fun j : Fin kt ↦ b ≤ j.1} ≃ Fin (kt - b) :=
    { toFun := fun j ↦ ⟨j.1.1 - b, by
        have hj : j.1.1 < kt := j.1.isLt
        have hb' : b ≤ j.1.1 := (Finset.mem_filter.mp j.2).2
        omega⟩
      invFun := fun m ↦ ⟨⟨m.1 + b, by
        have hm : m.1 < kt - b := m.2
        omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
      left_inv := fun j ↦ by
        have hj : b ≤ j.1.1 := (Finset.mem_filter.mp j.2).2
        ext; simp only; omega
      right_inv := fun m ↦ by ext; simp only; omega }
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_fin]

private lemma swapIdxSet_inter_card {t kt a b : ℕ} (hab : a ≤ b) (hb : b ≤ kt) :
    (swapIdxSet t kt a ∩ swapIdxSet t kt b).card = t + (kt - b) + a := by
  classical
  have hint : swapIdxSet t kt a ∩ swapIdxSet t kt b =
      Finset.disjSum Finset.univ
        (Finset.disjSum (Finset.univ.filter fun j : Fin kt ↦ b ≤ j.1)
          (Finset.univ.filter fun j : Fin kt ↦ j.1 < a)) := by
    ext p
    rcases p with i | (j | j)
    · simp [swapIdxSet, Finset.inl_mem_disjSum]
    · simp only [swapIdxSet, Finset.mem_inter, Finset.inr_mem_disjSum, Finset.inl_mem_disjSum,
        Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · simp only [swapIdxSet, Finset.mem_inter, Finset.inr_mem_disjSum, Finset.mem_filter,
        Finset.mem_univ, true_and]
      omega
  rw [hint]
  simp only [Finset.card_disjSum, Finset.card_univ, Fintype.card_fin,
    card_fin_filter_ge kt b hb, card_fin_filter_lt kt a (hab.trans hb)]
  omega

private lemma swapIdxSet_inter_right_card {t kt a : ℕ} (ha : a ≤ kt) :
    (swapIdxSet t kt a ∩ Finset.disjSum Finset.univ (Finset.disjSum ∅ Finset.univ)).card =
      t + a := by
  classical
  have hint : swapIdxSet t kt a ∩ Finset.disjSum Finset.univ (Finset.disjSum ∅ Finset.univ) =
      Finset.disjSum Finset.univ
        (Finset.disjSum ∅ (Finset.univ.filter fun j : Fin kt ↦ j.1 < a)) := by
    ext p
    rcases p with i | (j | j)
    · simp [swapIdxSet, Finset.inl_mem_disjSum]
    · simp [swapIdxSet, Finset.inr_mem_disjSum, Finset.inl_mem_disjSum]
    · simp [swapIdxSet, Finset.inr_mem_disjSum]
  rw [hint]
  simp only [Finset.card_disjSum, Finset.card_univ, Fintype.card_fin, Finset.card_empty, zero_add,
    card_fin_filter_lt kt a ha]

private lemma exists_walk_case1b {F : Type*} [Field F] [Finite F]
    {n k : ℕ} (h2k : 2 * k ≤ n) {S : Finset ℕ} (hS_ne : S.Nonempty) (hsk : S.min' hS_ne < k)
    (v w : {W : Submodule F (Fin n → F) // Module.finrank F W = k})
    (hts : Module.finrank F ↥(v.1 ⊓ w.1) < S.min' hS_ne) :
    (genGrassmannGraph F n k S).edist v w ≤
      (Nat.ceil ((k - Module.finrank F ↥(v.1 ⊓ w.1) : ℚ) / (k - S.min' hS_ne)) : ℕ) := by
  let s := S.min' hS_ne
  let t := Module.finrank F ↥(v.1 ⊓ w.1)
  let d' := Nat.ceil ((k - t : ℚ) / (k - s))
  change (genGrassmannGraph F n k S).edist v w ≤ d'
  have hks_pos : 0 < k - s := by omega
  have hd'_eq : d' = (k - t + (k - s) - 1) / (k - s) := by
    dsimp [d']
    rw [← Nat.cast_sub (by omega : t ≤ k), ← Nat.cast_sub hsk.le, Nat.ceil_div_eq_add_sub_one_div]
  by_cases hkt : 2 * s ≤ k + t
  · have hd'_two : d' = 2 := by
      rw [hd'_eq]
      have hge := (Nat.le_div_iff_mul_le hks_pos).mpr (by omega : 2 * (k - s) ≤ k - t + (k - s) - 1)
      have hlt := (Nat.div_lt_iff_lt_mul hks_pos).mpr (by omega : k - t + (k - s) - 1 < 3 * (k - s))
      omega
    rw [hd'_two]
    exact edist_le_two_of_add_ge h2k hS_ne hsk v w hkt
  have hkt_lt : k + t < 2 * s := lt_of_not_ge hkt
  have hd'_ge_three : 3 ≤ d' := by
    rw [hd'_eq]
    exact (Nat.le_div_iff_mul_le hks_pos).mpr (by omega)
  let bX := Module.finBasis F ↥(v.1 ⊓ w.1)
  let x : Fin t → (Fin n → F) := fun j ↦ (bX j).1
  let I_v := (v.1 ⊓ w.1).comap v.1.subtype
  have hI_v_dim : Module.finrank F I_v = t :=
    (Submodule.comapSubtypeEquivOfLe (inf_le_left : v.1 ⊓ w.1 ≤ v.1)).finrank_eq
  let Qv := v.1 ⧸ I_v
  have hQv_dim : Module.finrank F Qv = k - t := by rw [Submodule.finrank_quotient, v.2, hI_v_dim]
  let bQv := Module.finBasisOfFinrankEq F Qv hQv_dim
  have hy_exists : ∀ j : Fin (k - t), ∃ y0 : v.1, I_v.mkQ y0 = bQv j :=
    fun j ↦ I_v.mkQ_surjective (bQv j)
  let y : Fin (k - t) → (Fin n → F) := fun j ↦ (Classical.choose (hy_exists j)).1
  let I_w := (v.1 ⊓ w.1).comap w.1.subtype
  have hI_w_dim : Module.finrank F I_w = t :=
    (Submodule.comapSubtypeEquivOfLe (inf_le_right : v.1 ⊓ w.1 ≤ w.1)).finrank_eq
  let Qw := w.1 ⧸ I_w
  have hQw_dim : Module.finrank F Qw = k - t := by rw [Submodule.finrank_quotient, w.2, hI_w_dim]
  let bQw := Module.finBasisOfFinrankEq F Qw hQw_dim
  have hz_exists : ∀ j : Fin (k - t), ∃ z0 : w.1, I_w.mkQ z0 = bQw j :=
    fun j ↦ I_w.mkQ_surjective (bQw j)
  let z : Fin (k - t) → (Fin n → F) := fun j ↦ (Classical.choose (hz_exists j)).1
  have hy_mem : ∀ j, y j ∈ v.1 := fun j ↦ (Classical.choose (hy_exists j)).2
  have hz_mem : ∀ j, z j ∈ w.1 := fun j ↦ (Classical.choose (hz_exists j)).2
  have hy_spec : ∀ j, I_v.mkQ ⟨y j, hy_mem j⟩ = bQv j := fun j ↦ Classical.choose_spec (hy_exists j)
  have hz_spec : ∀ j, I_w.mkQ ⟨z j, hz_mem j⟩ = bQw j := fun j ↦ Classical.choose_spec (hz_exists j)
  let uFam : Fin t ⊕ Fin (k - t) ⊕ Fin (k - t) → (Fin n → F) := Sum.elim x (Sum.elim y z)
  have hxy_li : LinearIndependent F (Sum.elim x y) := by
    have hq : LinearIndependent F (Submodule.Quotient.mk (p := I_v) ∘
        fun j : Fin (k - t) ↦ (⟨y j, hy_mem j⟩ : v.1)) := by
      have heq : (Submodule.Quotient.mk (p := I_v) ∘
          fun j : Fin (k - t) ↦ (⟨y j, hy_mem j⟩ : v.1)) = bQv := funext hy_spec
      exact heq ▸ bQv.linearIndependent
    have hli_v : LinearIndependent F
        (fun i : Fin t ↦ (Submodule.comapSubtypeEquivOfLe inf_le_left).symm (bX i)) :=
      bX.linearIndependent.map'
        (Submodule.comapSubtypeEquivOfLe (inf_le_left : v.1 ⊓ w.1 ≤ v.1)).symm.toLinearMap
        (LinearEquiv.ker _)
    have hsub := hli_v.sumElim_of_quotient (fun j ↦ (⟨y j, hy_mem j⟩ : v.1)) hq
    have hmap := hsub.map' v.1.subtype (Submodule.ker_subtype _)
    convert hmap using 1
    ext (i | j) <;> rfl
  have hz_q_li : LinearIndependent F (Submodule.Quotient.mk (p := I_w) ∘
      fun j : Fin (k - t) ↦ (⟨z j, hz_mem j⟩ : w.1)) := by
    have heq : (Submodule.Quotient.mk (p := I_w) ∘
        fun j : Fin (k - t) ↦ (⟨z j, hz_mem j⟩ : w.1)) = bQw := funext hz_spec
    exact heq ▸ bQw.linearIndependent
  have huFam_li : LinearIndependent F uFam := by
    have hq : LinearIndependent F (Submodule.Quotient.mk (p := v.1) ∘ z) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hsum_v : ∑ j : Fin (k - t), c j • z j ∈ v.1 := by
        have hmk : v.1.mkQ (∑ j : Fin (k - t), c j • z j) = 0 := by
          simpa [map_sum, map_smul] using hc
        exact (Submodule.Quotient.mk_eq_zero v.1).mp hmk
      have hsum_w : ∑ j : Fin (k - t), c j • z j ∈ w.1 :=
        Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hz_mem j)
      have hIw : (⟨∑ j, c j • z j, hsum_w⟩ : w.1) ∈ I_w := ⟨hsum_v, hsum_w⟩
      have hmkw : ∑ j : Fin (k - t), c j • Submodule.Quotient.mk (p := I_w)
          (⟨z j, hz_mem j⟩ : w.1) = 0 := by
        have h1 : I_w.mkQ ⟨∑ j, c j • z j, hsum_w⟩ = 0 :=
          (Submodule.Quotient.mk_eq_zero I_w).mpr hIw
        have h2 : (⟨∑ j, c j • z j, hsum_w⟩ : w.1) =
            ∑ j, c j • (⟨z j, hz_mem j⟩ : w.1) := by
          ext p; simp [Finset.sum_apply]
        rwa [h2, map_sum, Finset.sum_congr rfl fun j _ ↦ map_smul _ _ _] at h1
      exact Fintype.linearIndependent_iff.mp hz_q_li c hmkw
    have hli_v : LinearIndependent F (fun p : Fin t ⊕ Fin (k - t) ↦
        (⟨Sum.elim x y p, match p with | .inl i => (bX i).2.1 | .inr j => hy_mem j⟩ : v.1)) :=
      LinearIndependent.of_comp v.1.subtype (by convert hxy_li using 1; ext (i | j) <;> rfl)
    have hsub := hli_v.sumElim_of_quotient z hq
    have hassoc : LinearIndependent F
        (uFam ∘ (Equiv.sumAssoc (Fin t) (Fin (k - t)) (Fin (k - t)))) := by
      convert hsub using 1
      ext ((i | j) | j) <;> rfl
    have hcomp := hassoc.comp (Equiv.sumAssoc (Fin t) (Fin (k - t)) (Fin (k - t))).symm
      (Equiv.sumAssoc _ _ _).symm.injective
    convert hcomp using 1
    ext (i | (j | j)) <;> simp
  have huFam_span_dim : ∀ A : Finset (Fin t ⊕ Fin (k - t) ⊕ Fin (k - t)),
      Module.finrank F ↥(Submodule.span F (uFam '' (A : Set _))) = A.card := by
    intro A
    have hcomp : LinearIndependent F (fun a : A ↦ uFam a.1) :=
      huFam_li.comp (fun a : A ↦ a.1) Subtype.coe_injective
    have hrange : Set.range (fun a : A ↦ uFam a.1) = uFam '' (A : Set _) := by ext v0; simp
    rw [← hrange, finrank_span_eq_card hcomp, Fintype.card_coe]
  have huFam_span_inter : ∀ A B : Finset (Fin t ⊕ Fin (k - t) ⊕ Fin (k - t)),
      Submodule.span F (uFam '' (A : Set _)) ⊓ Submodule.span F (uFam '' (B : Set _)) =
        Submodule.span F (uFam '' ((A ∩ B : Finset _) : Set _)) := by
    intro A B
    have hsup : Submodule.span F (uFam '' (A : Set _)) ⊔
        Submodule.span F (uFam '' (B : Set _)) =
        Submodule.span F (uFam '' ((A ∪ B : Finset _) : Set _)) := by
      rw [Finset.coe_union, Set.image_union, Submodule.span_union]
    have hsub_inf : Submodule.span F (uFam '' ((A ∩ B : Finset _) : Set _)) ≤
        Submodule.span F (uFam '' (A : Set _)) ⊓ Submodule.span F (uFam '' (B : Set _)) :=
      le_inf
        (Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr Finset.inter_subset_left)))
        (Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr Finset.inter_subset_right)))
    refine (Submodule.eq_of_le_of_finrank_eq hsub_inf ?_).symm
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq
      (Submodule.span F (uFam '' (A : Set _))) (Submodule.span F (uFam '' (B : Set _)))
    rw [hsup, huFam_span_dim (A ∪ B), huFam_span_dim A, huFam_span_dim B] at hmod
    have hcard := Finset.card_union_add_card_inter A B
    rw [huFam_span_dim (A ∩ B)]
    omega
  let uSub : ℕ → Submodule F (Fin n → F) :=
    fun i ↦ Submodule.span F (uFam '' (swapIdxSet t (k - t) (i * (k - s)) : Set _))
  have hv_eq_u0 : v.1 = uSub 0 := by
    have hsub : uSub 0 ≤ v.1 := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a, ha, rfl⟩
      rcases a with i | (j | j)
      · exact (bX i).2.1
      · exact hy_mem j
      · simp [swapIdxSet, Finset.inr_mem_disjSum] at ha
    have hcard0 : (swapIdxSet t (k - t) (0 * (k - s))).card = Module.finrank F v.1 := by
      have h0 : (swapIdxSet t (k - t) (0 * (k - s))).card = t + (k - t) :=
        swapIdxSet_card t (k - t) (0 * (k - s))
      rw [h0, v.2]; omega
    exact (Submodule.eq_of_le_of_finrank_eq hsub (by rw [huFam_span_dim, hcard0])).symm
  let idxW : Finset (Fin t ⊕ Fin (k - t) ⊕ Fin (k - t)) :=
    Finset.disjSum Finset.univ (Finset.disjSum ∅ Finset.univ)
  have hw_eq : w.1 = Submodule.span F (uFam '' (idxW : Set _)) := by
    have hsub : Submodule.span F (uFam '' (idxW : Set _)) ≤ w.1 := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a, ha, rfl⟩
      rcases a with i | (j | j)
      · exact (bX i).2.2
      · simp [idxW, Finset.inr_mem_disjSum] at ha
      · exact hz_mem j
    have hcard : idxW.card = k := by
      simp only [idxW, Finset.card_disjSum, Finset.card_univ, Fintype.card_fin,
        Finset.card_empty, zero_add]
      omega
    exact (Submodule.eq_of_le_of_finrank_eq hsub (by rw [huFam_span_dim, hcard, w.2])).symm
  have hd2_bound : (d' - 2) * (k - s) ≤ k - t := by
    have hlt : (d' - 1) * (k - s) < k - t := by
      by_contra hge
      push Not at hge
      have hdiv_lt := (Nat.div_lt_iff_lt_mul hks_pos).mpr (by
        have h1 : (d' - 1 + 1) * (k - s) = (d' - 1) * (k - s) + (k - s) :=
          Nat.succ_mul (d' - 1) (k - s)
        omega : k - t + (k - s) - 1 < (d' - 1 + 1) * (k - s))
      omega
    have h1 : (d' - 2) * (k - s) + (k - s) = (d' - 1) * (k - s) := by
      rw [← show d' - 2 + 1 = d' - 1 by omega, Nat.succ_mul]
    omega
  let mkV : ∀ i, i * (k - s) ≤ k - t →
      {W : Submodule F (Fin n → F) // Module.finrank F W = k} := fun i _ ↦
    ⟨uSub i, by rw [huFam_span_dim, swapIdxSet_card]; omega⟩
  have hstep_adj : ∀ i, (hi : (i + 1) * (k - s) ≤ k - t) →
      (genGrassmannGraph F n k S).Adj
        (mkV i (le_trans (Nat.mul_le_mul_right _ (Nat.le_succ i)) hi))
        (mkV (i + 1) hi) := by
    intro i hi
    have hi0 : i * (k - s) ≤ k - t :=
      le_trans (Nat.mul_le_mul_right _ (Nat.le_succ i)) hi
    have hle : i * (k - s) ≤ (i + 1) * (k - s) := Nat.mul_le_mul_right _ (Nat.le_succ i)
    have hinter_dim : Module.finrank F ↥(uSub i ⊓ uSub (i + 1)) = s := by
      dsimp [uSub]
      rw [huFam_span_inter, huFam_span_dim, swapIdxSet_inter_card hle hi]
      have hmul : (i + 1) * (k - s) = i * (k - s) + (k - s) := Nat.succ_mul i (k - s)
      omega
    have hne : mkV i hi0 ≠ mkV (i + 1) hi := fun heq ↦ by
      have heq' : uSub i = uSub (i + 1) := congrArg Subtype.val heq
      rw [heq', inf_idem, (mkV (i + 1) hi).2] at hinter_dim
      omega
    refine ⟨hne, ?_⟩
    change Module.finrank F ↥(uSub i ⊓ uSub (i + 1)) ∈ S
    rw [hinter_dim]
    exact Finset.min'_mem S hS_ne
  have hwalk : ∀ m (hm : m ≤ d' - 2),
      (genGrassmannGraph F n k S).edist v
        (mkV m (le_trans (Nat.mul_le_mul_right _ hm) hd2_bound)) ≤ m := by
    intro m hm
    induction m with
    | zero =>
      have hv_sub : mkV 0 (by omega) = v := Subtype.ext hv_eq_u0.symm
      rw [hv_sub, SimpleGraph.edist_self]
      exact le_rfl
    | succ m ih =>
      have hm_le : m ≤ d' - 2 := Nat.le_of_succ_le hm
      have hmul_le : (m + 1) * (k - s) ≤ k - t :=
        le_trans (Nat.mul_le_mul_right _ hm) hd2_bound
      have hadj : (genGrassmannGraph F n k S).Adj
          (mkV m (le_trans (Nat.mul_le_mul_right _ hm_le) hd2_bound)) (mkV (m + 1) hmul_le) :=
        hstep_adj m hmul_le
      calc
        (genGrassmannGraph F n k S).edist v (mkV (m + 1) hmul_le)
            ≤ (genGrassmannGraph F n k S).edist v
                (mkV m (le_trans (Nat.mul_le_mul_right _ hm_le) hd2_bound)) +
              (genGrassmannGraph F n k S).edist
                (mkV m (le_trans (Nat.mul_le_mul_right _ hm_le) hd2_bound))
                (mkV (m + 1) hmul_le) := SimpleGraph.edist_triangle
        _ ≤ (m : ℕ∞) + 1 := add_le_add (ih hm_le) hadj.toWalk.edist_le
        _ = ((m + 1 : ℕ) : ℕ∞) := by norm_cast
  let uEnd := mkV (d' - 2) hd2_bound
  have hw_inter_dim : Module.finrank F ↥(uEnd.1 ⊓ w.1) = t + (d' - 2) * (k - s) := by
    change Module.finrank F ↥(uSub (d' - 2) ⊓ w.1) = t + (d' - 2) * (k - s)
    dsimp [uSub]
    rw [hw_eq, huFam_span_inter, huFam_span_dim, swapIdxSet_inter_right_card hd2_bound]
  have hkt_end : 2 * s ≤ k + Module.finrank F ↥(uEnd.1 ⊓ w.1) := by
    rw [hw_inter_dim]
    have hle : k - t ≤ d' * (k - s) := by
      have hdiv : (k - t : ℚ) / (k - s) ≤ (d' : ℚ) := Nat.le_ceil _
      have hksQ : (0 : ℚ) < ((k - s : ℕ) : ℚ) := Nat.cast_pos.mpr hks_pos
      rw [← Nat.cast_sub hsk.le] at hdiv
      have hmulQ := (div_le_iff₀ hksQ).mp hdiv
      rw [← Nat.cast_sub (by omega : t ≤ k), ← Nat.cast_mul] at hmulQ
      exact Nat.cast_le.mp hmulQ
    have h3 : (d' - 2) * (k - s) + 2 * (k - s) = d' * (k - s) := by
      rw [← add_mul, show d' - 2 + 2 = d' by omega]
    omega
  calc
    (genGrassmannGraph F n k S).edist v w
        ≤ (genGrassmannGraph F n k S).edist v uEnd + (genGrassmannGraph F n k S).edist uEnd w :=
      SimpleGraph.edist_triangle
    _ ≤ ((d' - 2 : ℕ) : ℕ∞) + 2 :=
      add_le_add (hwalk (d' - 2) le_rfl) (edist_le_two_of_add_ge h2k hS_ne hsk uEnd w hkt_end)
    _ = (d' : ℕ∞) := by norm_cast; omega

private lemma walk_length_ge_div {F : Type*} [Field F] {n k : ℕ} {S : Finset ℕ}
    (hS_ne : S.Nonempty) (hsk : S.min' hS_ne < k)
    {v w : {W : Submodule F (Fin n → F) // Module.finrank F W = k}}
    (p : (genGrassmannGraph F n k S).Walk v w) :
    k - Module.finrank F ↥(v.1 ⊓ w.1) ≤ p.length * (k - S.min' hS_ne) := by
  let s := S.min' hS_ne
  induction p with
  | @nil v0 => rw [inf_idem, v0.2, Nat.sub_self, Walk.length_nil, zero_mul]
  | @cons a b c hadj q ih =>
    have hadj_ge : s ≤ Module.finrank F ↥(a.1 ⊓ b.1) := by
      rw [genGrassmannGraph_adj] at hadj
      exact Finset.min'_le S _ hadj.2
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq (b.1 ⊓ a.1) (b.1 ⊓ c.1)
    have hsup_le : Module.finrank F ↥((b.1 ⊓ a.1) ⊔ (b.1 ⊓ c.1)) ≤ k :=
      (Submodule.finrank_mono (sup_le inf_le_left inf_le_left)).trans_eq b.2
    have hinf_le : Module.finrank F ↥((b.1 ⊓ a.1) ⊓ (b.1 ⊓ c.1)) ≤
        Module.finrank F ↥(a.1 ⊓ c.1) :=
      Submodule.finrank_mono (le_inf (inf_le_left.trans inf_le_right)
        (inf_le_right.trans inf_le_right))
    have hstep : Module.finrank F ↥(b.1 ⊓ c.1) + s ≤ k + Module.finrank F ↥(a.1 ⊓ c.1) := by
      rw [inf_comm b.1 a.1] at hmod hsup_le hinf_le
      omega
    have hlen : (Walk.cons hadj q).length = q.length + 1 := Walk.length_cons hadj q
    have hmul : (q.length + 1) * (k - s) = q.length * (k - s) + (k - s) :=
      Nat.succ_mul q.length (k - s)
    rw [hlen, hmul]
    have hbc_le : Module.finrank F ↥(b.1 ⊓ c.1) ≤ k :=
      (Submodule.finrank_mono inf_le_left).trans_eq b.2
    have hac_le : Module.finrank F ↥(a.1 ⊓ c.1) ≤ k :=
      (Submodule.finrank_mono inf_le_left).trans_eq a.2
    have hq_le : k - Module.finrank F ↥(b.1 ⊓ c.1) ≤ q.length * (k - s) := ih
    omega

private lemma le_edist_of_lt_min {F : Type*} [Field F] {n k : ℕ} {S : Finset ℕ}
    (hS_ne : S.Nonempty) (hsk : S.min' hS_ne < k)
    (v w : {W : Submodule F (Fin n → F) // Module.finrank F W = k}) :
    (Nat.ceil ((k - Module.finrank F ↥(v.1 ⊓ w.1) : ℚ) / (k - S.min' hS_ne)) : ℕ) ≤
      (genGrassmannGraph F n k S).edist v w := by
  refine le_iInf fun p ↦ Nat.cast_le.mpr ?_
  have hwalk := walk_length_ge_div hS_ne hsk p
  have hks_pos : 0 < k - S.min' hS_ne := by omega
  have ht_le : Module.finrank F ↥(v.1 ⊓ w.1) ≤ k :=
    (Submodule.finrank_mono inf_le_left).trans_eq v.2
  refine Nat.ceil_le.mpr ?_
  have hks_posQ : (0 : ℚ) < ((k - S.min' hS_ne : ℕ) : ℚ) := Nat.cast_pos.mpr hks_pos
  have hcast2 : ((k - S.min' hS_ne : ℕ) : ℚ) = (k : ℚ) - S.min' hS_ne := Nat.cast_sub hsk.le
  rw [← hcast2, div_le_iff₀ hks_posQ]
  have hcast : ((k - Module.finrank F ↥(v.1 ⊓ w.1) : ℕ) : ℚ) =
      (k : ℚ) - Module.finrank F ↥(v.1 ⊓ w.1) := Nat.cast_sub ht_le
  rw [← hcast, ← Nat.cast_mul]
  exact Nat.cast_le.mpr hwalk

/-- **Diameter of generalized Grassmann graphs for $n \ge 2k$**:
over a finite field `F`, when `2 * k ≤ n` and `S` is a nonempty proper subset of `Finset.range k`
with `s = S.min' hS_ne`, the diameter of `genGrassmannGraph F n k S` is `2` if `s = 0` and
`Nat.ceil ((k : ℚ) / (k - s))` if `s ≠ 0`. -/
theorem diam_genGrassmannGraph {F : Type*} [Field F] [Finite F]
    {n k : ℕ} (h2k : 2 * k ≤ n) {S : Finset ℕ}
    (hS_sub : S ⊆ Finset.range k) (hS_ne : S.Nonempty) (hS_proper : S ≠ Finset.range k) :
    (genGrassmannGraph F n k S).diam =
      if S.min' hS_ne = 0 then 2 else Nat.ceil ((k : ℚ) / (k - S.min' hS_ne)) := by
  let s := S.min' hS_ne
  have hs_mem : s ∈ S := Finset.min'_mem S hS_ne
  have hs_lt : s < k := Finset.mem_range.mp (hS_sub hs_mem)
  have hmissing : ∃ r ∈ Finset.range k, r ∉ S := by
    by_contra h
    push Not at h
    exact hS_proper (Finset.Subset.antisymm hS_sub h)
  obtain ⟨r, hr_range, hr_not⟩ := hmissing
  have hr_lt : r < k := Finset.mem_range.mp hr_range
  obtain ⟨v0, -, hv0⟩ := Submodule.exists_le_and_finrank_eq (⊤ : Submodule F (Fin n → F)) (h := k)
    (by rw [finrank_top, Module.finrank_fin_fun]; omega)
  obtain ⟨w0, hw0, hvw_inf⟩ := Submodule.exists_finrank_eq_and_finrank_inf_eq v0 (h := r) (k := k)
    (by rw [hv0]; exact hr_lt.le) hr_lt.le (by rw [hv0, Module.finrank_fin_fun]; omega)
  let v : {W : Submodule F (Fin n → F) // Module.finrank F W = k} := ⟨v0, hv0⟩
  let w : {W : Submodule F (Fin n → F) // Module.finrank F W = k} := ⟨w0, hw0⟩
  have hvw_ne : v ≠ w := fun heq ↦ by
    have heq' : v0 = w0 := congrArg Subtype.val heq
    rw [heq', inf_idem, hw0] at hvw_inf; omega
  have hvw_not_adj : ¬ (genGrassmannGraph F n k S).Adj v w := fun h ↦ by
    rw [genGrassmannGraph_adj, inf_comm, hvw_inf] at h
    exact hr_not h.2
  have htwo_le_ediam : (2 : ℕ∞) ≤ (genGrassmannGraph F n k S).ediam := by
    have hgt1 : 1 < (genGrassmannGraph F n k S).edist v w := by
      have hpos : 0 < (genGrassmannGraph F n k S).edist v w := edist_pos_of_ne hvw_ne
      have hne1 : (genGrassmannGraph F n k S).edist v w ≠ 1 :=
        mt (SimpleGraph.edist_eq_one_iff_adj.mp) hvw_not_adj
      exact lt_of_le_of_ne (Order.one_le_iff_pos.mpr hpos) (Ne.symm hne1)
    have h2le : (2 : ℕ∞) ≤ (genGrassmannGraph F n k S).edist v w := by
      rw [← one_add_one_eq_two]
      exact Order.add_one_le_of_lt hgt1
    exact h2le.trans edist_le_ediam
  by_cases hs0 : s = 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hs0 h]
    have hediam_le : (genGrassmannGraph F n k S).ediam ≤ 2 :=
      ediam_le_of_edist_le fun a b ↦
        edist_le_two_of_le_inf h2k hS_ne hs_lt a b
          (by rw [show S.min' hS_ne = 0 from hs0]; exact Nat.zero_le _)
    have hediam_eq : (genGrassmannGraph F n k S).ediam = 2 := le_antisymm hediam_le htwo_le_ediam
    rw [SimpleGraph.diam, hediam_eq]
    rfl
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs0]
    let D := Nat.ceil ((k : ℚ) / (k - s))
    change (genGrassmannGraph F n k S).diam = D
    have hks_pos : 0 < k - s := by omega
    have hD_eq : D = (k + (k - s) - 1) / (k - s) := by
      dsimp [D]
      rw [← Nat.cast_sub hs_lt.le, Nat.ceil_div_eq_add_sub_one_div]
    have hD_ge2 : 2 ≤ D := by
      rw [hD_eq]
      exact (Nat.le_div_iff_mul_le hks_pos).mpr (by omega)
    have hediam_le : (genGrassmannGraph F n k S).ediam ≤ D := by
      refine ediam_le_of_edist_le fun a b ↦ ?_
      by_cases hts : s ≤ Module.finrank F ↥(a.1 ⊓ b.1)
      · exact (edist_le_two_of_le_inf h2k hS_ne hs_lt a b hts).trans
          (by exact_mod_cast hD_ge2)
      · have hwalk := exists_walk_case1b h2k hS_ne hs_lt a b (lt_of_not_ge hts)
        have hceil_le : Nat.ceil ((k - Module.finrank F ↥(a.1 ⊓ b.1) : ℚ) / (k - s)) ≤ D := by
          refine Nat.ceil_mono ?_
          apply div_le_div_of_nonneg_right (by linarith)
          rw [← Nat.cast_sub hs_lt.le]
          positivity
        exact hwalk.trans (Nat.cast_le.mpr hceil_le)
    obtain ⟨v0', -, hv0'⟩ := Submodule.exists_le_and_finrank_eq (⊤ : Submodule F (Fin n → F))
      (h := k) (by rw [finrank_top, Module.finrank_fin_fun]; omega)
    obtain ⟨w0', hw0', hvw_inf'⟩ :=
      Submodule.exists_finrank_eq_and_finrank_inf_eq v0' (h := 0) (k := k)
        (Nat.zero_le _) (Nat.zero_le _) (by rw [hv0', Module.finrank_fin_fun]; omega)
    let v' : {W : Submodule F (Fin n → F) // Module.finrank F W = k} := ⟨v0', hv0'⟩
    let w' : {W : Submodule F (Fin n → F) // Module.finrank F W = k} := ⟨w0', hw0'⟩
    have hD_le_ediam : (D : ℕ∞) ≤ (genGrassmannGraph F n k S).ediam := by
      have h1 := le_edist_of_lt_min hS_ne hs_lt v' w'
      have hinter0 : Module.finrank F ↥(v'.1 ⊓ w'.1) = 0 := by
        change Module.finrank F ↥(v0' ⊓ w0') = 0
        rwa [inf_comm]
      rw [hinter0, Nat.cast_zero, sub_zero] at h1
      exact h1.trans edist_le_ediam
    have hediam_eq : (genGrassmannGraph F n k S).ediam = D := le_antisymm hediam_le hD_le_ediam
    rw [SimpleGraph.diam, hediam_eq, ENat.toNat_natCast]

end Diameter

/-! ### 3. Duality Isomorphism and General Diameter -/

section DualityAndGeneralDiameter

private def dotForm (F : Type*) [Field F] (n : ℕ) :
    LinearMap.BilinForm F (Fin n → F) :=
  Matrix.toBilin' (1 : Matrix (Fin n) (Fin n) F)

private lemma dotForm_apply {F : Type*} [Field F] {n : ℕ} (x y : Fin n → F) :
    dotForm F n x y = dotProduct x y := by
  simp [dotForm, Matrix.toBilin'_apply', Matrix.one_mulVec]

private lemma dotForm_nondegenerate (F : Type*) [Field F] (n : ℕ) :
    (dotForm F n).Nondegenerate := by
  rw [dotForm, LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero, Matrix.det_one]
  exact one_ne_zero

private lemma dotForm_isRefl (F : Type*) [Field F] (n : ℕ) :
    (dotForm F n).IsRefl :=
  ((Matrix.isSymm_toBilin'_iff_isSymm).mpr Matrix.isSymm_one).isRefl

private lemma dotForm_orthogonal_sup (F : Type*) [Field F] (n : ℕ)
    (U W : Submodule F (Fin n → F)) :
    (dotForm F n).orthogonal (U ⊔ W) = (dotForm F n).orthogonal U ⊓ (dotForm F n).orthogonal W := by
  ext y
  simp only [LinearMap.BilinForm.mem_orthogonal_iff, Submodule.mem_inf]
  refine ⟨fun h ↦ ⟨fun u hu ↦ h u (Submodule.mem_sup_left hu),
      fun w hw ↦ h w (Submodule.mem_sup_right hw)⟩, fun ⟨hU, hW⟩ x hx ↦ ?_⟩
  rcases Submodule.mem_sup.mp hx with ⟨u, hu, w, hw, rfl⟩
  rw [map_add, LinearMap.add_apply, hU u hu, hW w hw, add_zero]

private lemma dotForm_orthogonal_inf (F : Type*) [Field F] (n : ℕ)
    (U W : Submodule F (Fin n → F)) :
    (dotForm F n).orthogonal (U ⊓ W) = (dotForm F n).orthogonal U ⊔ (dotForm F n).orthogonal W := by
  have hnd := dotForm_nondegenerate F n
  have hrfl := dotForm_isRefl F n
  have h1 := dotForm_orthogonal_sup F n ((dotForm F n).orthogonal U) ((dotForm F n).orthogonal W)
  rw [LinearMap.BilinForm.orthogonal_orthogonal hnd hrfl U,
    LinearMap.BilinForm.orthogonal_orthogonal hnd hrfl W] at h1
  have h2 := congrArg ((dotForm F n).orthogonal) h1
  rw [LinearMap.BilinForm.orthogonal_orthogonal hnd hrfl] at h2
  exact h2.symm

private lemma dotForm_finrank_orthogonal_inf {F : Type*} [Field F] {n k : ℕ}
    (U W : Submodule F (Fin n → F)) (hU : Module.finrank F U = k)
    (hW : Module.finrank F W = k) :
    Module.finrank F ↥((dotForm F n).orthogonal U ⊓ (dotForm F n).orthogonal W) =
      Module.finrank F ↥(U ⊓ W) + n - 2 * k := by
  have hnd := dotForm_nondegenerate F n
  have hsup : (dotForm F n).orthogonal U ⊔ (dotForm F n).orthogonal W =
      (dotForm F n).orthogonal (U ⊓ W) := (dotForm_orthogonal_inf F n U W).symm
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq
    ((dotForm F n).orthogonal U) ((dotForm F n).orthogonal W)
  rw [hsup, LinearMap.BilinForm.finrank_orthogonal hnd U,
    LinearMap.BilinForm.finrank_orthogonal hnd W,
    LinearMap.BilinForm.finrank_orthogonal hnd (U ⊓ W), Module.finrank_fin_fun, hU, hW] at hmod
  have hinf_le : Module.finrank F ↥(U ⊓ W) ≤ k := (Submodule.finrank_mono inf_le_left).trans_eq hU
  omega

private lemma dotForm_finrank_inf_ge {F : Type*} [Field F] {n k : ℕ}
    (U W : Submodule F (Fin n → F)) (hU : Module.finrank F U = k)
    (hW : Module.finrank F W = k) :
    2 * k - n ≤ Module.finrank F ↥(U ⊓ W) := by
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq U W
  have hsup_le : Module.finrank F ↥(U ⊔ W) ≤ n := by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_le (U ⊔ W)
  rw [hU, hW] at hmod
  omega

private def dotPerp {F : Type*} [Field F] {n : ℕ}
    (W : Submodule F (Fin n → F)) : Submodule F (Fin n → F) where
  carrier := {y | ∀ x ∈ W, dotProduct x y = 0}
  zero_mem' x _ := dotProduct_zero x
  add_mem' {a b} ha hb x hx := by rw [dotProduct_add, ha x hx, hb x hx, add_zero]
  smul_mem' c {a} ha x hx := by rw [dotProduct_smul, ha x hx, smul_zero]

private lemma dotPerp_eq_orthogonal {F : Type*} [Field F] {n : ℕ}
    (W : Submodule F (Fin n → F)) : dotPerp W = (dotForm F n).orthogonal W := by
  ext y
  change (∀ x ∈ W, dotProduct x y = 0) ↔ _
  simp [LinearMap.BilinForm.mem_orthogonal_iff, dotForm_apply]

private lemma dotPerp_finrank {F : Type*} [Field F] {n : ℕ}
    (W : Submodule F (Fin n → F)) :
    Module.finrank F ↥(dotPerp W) = n - Module.finrank F W := by
  rw [dotPerp_eq_orthogonal,
    LinearMap.BilinForm.finrank_orthogonal (dotForm_nondegenerate F n) W, Module.finrank_fin_fun]

private lemma dotPerp_dotPerp {F : Type*} [Field F] {n : ℕ}
    (W : Submodule F (Fin n → F)) : dotPerp (dotPerp W) = W := by
  rw [dotPerp_eq_orthogonal, dotPerp_eq_orthogonal,
    LinearMap.BilinForm.orthogonal_orthogonal (dotForm_nondegenerate F n) (dotForm_isRefl F n)]

/-- **Orthogonal complement duality isomorphism**: for `k ≤ n`,
taking orthogonal complements with respect to `dotProduct` defines a graph isomorphism
between `genGrassmannGraph F n k S` and `genGrassmannGraph F n (n - k) S'`, where
`S' = (S.filter (fun x ↦ 2 * k - n ≤ x)).image (fun x ↦ x + n - 2 * k)`. -/
def genGrassmannGraphDualIso (F : Type*) [Field F] {n k : ℕ} (hkn : k ≤ n) (S : Finset ℕ) :
    genGrassmannGraph F n k S ≃g
      genGrassmannGraph F n (n - k)
        ((S.filter (fun x ↦ 2 * k - n ≤ x)).image (fun x ↦ x + n - 2 * k)) where
  toFun U := ⟨dotPerp U.1, by rw [dotPerp_finrank, U.2]⟩
  invFun W := ⟨dotPerp W.1, by rw [dotPerp_finrank, W.2]; omega⟩
  left_inv U := Subtype.ext (dotPerp_dotPerp U.1)
  right_inv W := Subtype.ext (dotPerp_dotPerp W.1)
  map_rel_iff' {U W} := by
    have horth_inj :
        (⟨dotPerp U.1, by rw [dotPerp_finrank, U.2]⟩ :
          {V : Submodule F (Fin n → F) // Module.finrank F V = n - k}) ≠
        ⟨dotPerp W.1, by rw [dotPerp_finrank, W.2]⟩ ↔ U ≠ W := by
      rw [not_iff_not]
      refine ⟨fun h ↦ Subtype.ext ?_, fun h ↦ by subst h; rfl⟩
      have hv := congrArg ((dotPerp (F := F) (n := n)) ∘ Subtype.val) h
      simpa only [Function.comp_apply, dotPerp_dotPerp] using hv
    have hdim_eq : Module.finrank F ↥(dotPerp U.1 ⊓ dotPerp W.1) =
        Module.finrank F ↥(U.1 ⊓ W.1) + n - 2 * k := by
      rw [dotPerp_eq_orthogonal, dotPerp_eq_orthogonal]
      exact dotForm_finrank_orthogonal_inf U.1 W.1 U.2 W.2
    have hge := dotForm_finrank_inf_ge U.1 W.1 U.2 W.2
    simp only [genGrassmannGraph_adj]
    change (⟨dotPerp U.1, _⟩ :
        {V : Submodule F (Fin n → F) // Module.finrank F V = n - k}) ≠
        ⟨dotPerp W.1, _⟩ ∧
        Module.finrank F ↥(dotPerp U.1 ⊓ dotPerp W.1) ∈
          (S.filter (fun x ↦ 2 * k - n ≤ x)).image (fun x ↦ x + n - 2 * k) ↔
      U ≠ W ∧ Module.finrank F ↥(U.1 ⊓ W.1) ∈ S
    rw [horth_inj, hdim_eq]
    refine and_congr_right fun _ ↦ ?_
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨x, ⟨hxS, hxge⟩, hxeq⟩
      have : Module.finrank F ↥(U.1 ⊓ W.1) = x := by omega
      rwa [this]
    · intro hmem
      exact ⟨Module.finrank F ↥(U.1 ⊓ W.1), ⟨hmem, hge⟩, rfl⟩

private lemma simpleGraph_iso_diam_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.diam = H.diam := by
  have hed : G.ediam = H.ediam := by
    rw [SimpleGraph.ediam_def, SimpleGraph.ediam_def]
    refine le_antisymm ?_ ?_
    · refine iSup_le fun ⟨u, v⟩ ↦ ?_
      rw [← SimpleGraph.Iso.edist_eq e u v]
      exact le_iSup (fun p : W × W ↦ H.edist p.1 p.2) (e u, e v)
    · refine iSup_le fun ⟨u, v⟩ ↦ ?_
      rw [← SimpleGraph.Iso.edist_eq e.symm u v]
      exact le_iSup (fun p : V × V ↦ G.edist p.1 p.2) (e.symm u, e.symm v)
  rw [SimpleGraph.diam, SimpleGraph.diam, hed]

/-- **General diameter of generalized Grassmann graphs**:
when `S ⊆ Finset.range k`, `S.Nonempty`, `S ≠ Finset.range k`, `2 * k - S.max' hS_ne ≤ n`, and
in the regime `n < 2 * k` we have `S ⊆ Finset.Icc (2 * k - n) (k - 1)` and
`S ≠ Finset.Icc (2 * k - n) (k - 1)` (making the dual adjacency set a proper nonempty subset of
`Finset.range (n - k)`), the diameter equals `2` if `s = 0` or `s = 2 * k - n`, and
`Nat.ceil ((min k (n - k) : ℚ) / (k - s))` otherwise, where `s = S.min' hS_ne`. -/
theorem diam_genGrassmannGraph_general {F : Type*} [Field F] [Finite F]
    {n k : ℕ} {S : Finset ℕ} (hS_sub : S ⊆ Finset.range k) (hS_ne : S.Nonempty)
    (hS_proper : S ≠ Finset.range k) (hn_ge : 2 * k - S.max' hS_ne ≤ n)
    (hS_duality : n < 2 * k →
      S ⊆ Finset.Icc (2 * k - n) (k - 1) ∧ S ≠ Finset.Icc (2 * k - n) (k - 1)) :
    (genGrassmannGraph F n k S).diam =
      if S.min' hS_ne = 0 ∨ S.min' hS_ne = 2 * k - n then 2
      else Nat.ceil ((min k (n - k) : ℚ) / (k - S.min' hS_ne)) := by
  let s := S.min' hS_ne
  have hs_mem : s ∈ S := Finset.min'_mem S hS_ne
  have hs_lt : s < k := Finset.mem_range.mp (hS_sub hs_mem)
  have hmax_lt : S.max' hS_ne < k := Finset.mem_range.mp (hS_sub (Finset.max'_mem S hS_ne))
  by_cases h2k : 2 * k ≤ n
  · have h2kn_zero : 2 * k - n = 0 := Nat.sub_eq_zero_of_le h2k
    have h2kQ : (2 : ℚ) * k ≤ n := by exact_mod_cast h2k
    have hminQ : min (k : ℚ) ((n : ℚ) - k) = k := min_eq_left (by linarith)
    rw [diam_genGrassmannGraph h2k hS_sub hS_ne hS_proper, h2kn_zero, hminQ]
    simp only [or_self]
  · have hn_lt : n < 2 * k := lt_of_not_ge h2k
    have hk_le_n : k ≤ n := by omega
    obtain ⟨hS_icc, hS_ne_icc⟩ := hS_duality hn_lt
    let S' := (S.filter (fun x ↦ 2 * k - n ≤ x)).image (fun x ↦ x + n - 2 * k)
    have hiso := genGrassmannGraphDualIso F hk_le_n S
    rw [simpleGraph_iso_diam_eq hiso]
    have hS'_sub : S' ⊆ Finset.range (n - k) := by
      intro y hy
      simp only [S', Finset.mem_image, Finset.mem_filter] at hy
      rcases hy with ⟨x, ⟨hxS, hxge⟩, rfl⟩
      have hxlt : x < k := Finset.mem_range.mp (hS_sub hxS)
      rw [Finset.mem_range]; omega
    have hs_ge : 2 * k - n ≤ s := (Finset.mem_Icc.mp (hS_icc hs_mem)).1
    have hS'_ne : S'.Nonempty :=
      ⟨s + n - 2 * k, Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨hs_mem, hs_ge⟩, rfl⟩⟩
    have hS'_proper : S' ≠ Finset.range (n - k) := by
      intro heq
      apply hS_ne_icc
      refine Finset.Subset.antisymm hS_icc fun x hx ↦ ?_
      have hx_icc := Finset.mem_Icc.mp hx
      have hy : x + n - 2 * k ∈ S' := by rw [heq, Finset.mem_range]; omega
      simp only [S', Finset.mem_image, Finset.mem_filter] at hy
      rcases hy with ⟨x', ⟨hx'S, hx'ge⟩, hx'eq⟩
      have hx'_eq : x' = x := by omega
      rwa [← hx'_eq]
    have h2nk : 2 * (n - k) ≤ n := by omega
    rw [diam_genGrassmannGraph h2nk hS'_sub hS'_ne hS'_proper]
    have hs'_eq : S'.min' hS'_ne = s + n - 2 * k := by
      refine le_antisymm ?_ ?_
      · exact Finset.min'_le S' _ (Finset.mem_image.mpr
          ⟨s, Finset.mem_filter.mpr ⟨hs_mem, hs_ge⟩, rfl⟩)
      · have hmin_mem := Finset.min'_mem S' hS'_ne
        simp only [S', Finset.mem_image, Finset.mem_filter] at hmin_mem
        rcases hmin_mem with ⟨x, ⟨hxS, hxge⟩, hxeq⟩
        have hsx : s ≤ x := Finset.min'_le S x hxS
        have hxlt : x < k := Finset.mem_range.mp (hS_sub hxS)
        have hxeq' : x + n - 2 * k = S'.min' hS'_ne := hxeq
        omega
    have hs0_ne : s ≠ 0 := by omega
    have hnQ : (n : ℚ) < 2 * k := by exact_mod_cast hn_lt
    have hminQ : min (k : ℚ) ((n : ℚ) - k) = (n - k : ℕ) := by
      rw [Nat.cast_sub hk_le_n]
      exact min_eq_right (by linarith)
    rw [hs'_eq, hminQ]
    change (if s + n - 2 * k = 0 then 2
        else Nat.ceil ((↑(n - k) : ℚ) / (↑(n - k) - ↑(s + n - 2 * k)))) =
      if s = 0 ∨ s = 2 * k - n then 2
      else Nat.ceil ((↑(n - k) : ℚ) / (↑k - ↑s))
    by_cases hs2kn : s = 2 * k - n
    · have hc1 : s + n - 2 * k = 0 := by omega
      have hc2 : s = 0 ∨ s = 2 * k - n := Or.inr hs2kn
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hc1 h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hc2 h)]
    · have hc1 : s + n - 2 * k ≠ 0 := by omega
      have hc2 : ¬ (s = 0 ∨ s = 2 * k - n) := fun h ↦ h.elim hs0_ne hs2kn
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hc2)]
      have hden_eq : (↑(n - k) : ℚ) - ↑(s + n - 2 * k) = (↑k : ℚ) - ↑s := by
        rw [Nat.cast_sub hk_le_n, Nat.cast_sub (by omega : 2 * k ≤ s + n),
          Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
        ring
      rw [hden_eq]

/-- **Erratum counterexample for  (complete graph when dual set
is all of `range (n - k)`)**: for `F = ZMod 2`, `n = 4`, `k = 3`, `S = {0, 2}` (a proper
nonempty subset of `{0, 1, 2}` with `n = 4 ≥ 2 * 3 - 2 = 4` and `min S = 0`), every pair of
distinct `3`-subspaces intersects in dimension `2 ∈ S`, so `genGrassmannGraph (ZMod 2) 4 3 {0, 2}`
is complete (`⊤`) with diameter `1 ≠ 2`. -/
theorem diam_genGrassmannGraph_errata_complete :
    (genGrassmannGraph (ZMod 2) 4 3 {0, 2}).diam = 1 := by
  have htop : genGrassmannGraph (ZMod 2) 4 3 {0, 2} = ⊤ := by
    ext U W
    simp only [genGrassmannGraph_adj, top_adj, Finset.mem_insert, Finset.mem_singleton,
      and_iff_left_iff_imp]
    intro hne
    have hge : 2 ≤ Module.finrank (ZMod 2) ↥(U.1 ⊓ W.1) := by
      have h := dotForm_finrank_inf_ge U.1 W.1 U.2 W.2
      omega
    have hle : Module.finrank (ZMod 2) ↥(U.1 ⊓ W.1) ≤ 3 :=
      (Submodule.finrank_mono inf_le_left).trans_eq U.2
    have hne3 : Module.finrank (ZMod 2) ↥(U.1 ⊓ W.1) ≠ 3 := fun heq ↦ by
      have hU : U.1 ⊓ W.1 = U.1 := Submodule.eq_of_le_of_finrank_eq inf_le_left (heq.trans U.2.symm)
      have hW : U.1 ⊓ W.1 = W.1 :=
        Submodule.eq_of_le_of_finrank_eq inf_le_right (heq.trans W.2.symm)
      exact hne (Subtype.ext (hU.symm.trans hW))
    right
    omega
  obtain ⟨v0, -, hv0⟩ := Submodule.exists_le_and_finrank_eq
    (⊤ : Submodule (ZMod 2) (Fin 4 → ZMod 2)) (h := 3) (by simp)
  obtain ⟨w0, hw0, hvw⟩ := Submodule.exists_finrank_eq_and_finrank_inf_eq v0 (h := 2) (k := 3)
    (by rw [hv0]; omega) (by omega) (by rw [hv0]; simp)
  have hne : (⟨v0, hv0⟩ :
      {W : Submodule (ZMod 2) (Fin 4 → ZMod 2) // Module.finrank (ZMod 2) W = 3}) ≠
      ⟨w0, hw0⟩ := fun heq ↦ by
    have h1 : v0 = w0 := congrArg Subtype.val heq
    rw [h1, inf_idem, hw0] at hvw
    omega
  have : Nontrivial {W : Submodule (ZMod 2) (Fin 4 → ZMod 2) // Module.finrank (ZMod 2) W = 3} :=
    ⟨⟨⟨v0, hv0⟩, ⟨w0, hw0⟩, hne⟩⟩
  rw [htop, SimpleGraph.diam_top]

/-- **Erratum counterexample for  (`S` not contained in
`Icc (2 * k - n) (k - 1)`)**: for `F = ZMod 2`, `n = 6`, `k = 4`, `S = {1, 2}` (a proper
nonempty subset of `{0, 1, 2, 3}` with `n = 6 ≥ 2 * 4 - 2 = 6`, `s = 1 ∉ {0, 2}`), the
dual adjacency set is `{0}`, giving diameter `2`, whereas
`Nat.ceil ((min 4 (6 - 4) : ℚ) / (4 - 1)) = 1`. -/
theorem diam_genGrassmannGraph_errata_shift :
    (genGrassmannGraph (ZMod 2) 6 4 {1, 2}).diam = 2 ∧
      Nat.ceil ((min 4 (6 - 4) : ℚ) / (4 - 1)) = 1 := by
  have hiso := genGrassmannGraphDualIso (ZMod 2) (n := 6) (k := 4) (by omega) {1, 2}
  have hS' :
      (({1, 2} : Finset ℕ).filter (fun x ↦ 2 * 4 - 6 ≤ x)).image (fun x ↦ x + 6 - 2 * 4) =
      ({0} : Finset ℕ) := by decide
  rw [simpleGraph_iso_diam_eq hiso]
  have hdiam : (genGrassmannGraph (ZMod 2) 6 (6 - 4)
      ((({1, 2} : Finset ℕ).filter (fun x ↦ 2 * 4 - 6 ≤ x)).image
        (fun x ↦ x + 6 - 2 * 4))).diam = 2 := by
    rw [hS']
    have h := diam_genGrassmannGraph (F := ZMod 2) (n := 6) (k := 2) (S := {0}) (by omega)
      (by decide) ⟨0, Finset.mem_singleton_self 0⟩ (by decide)
    simpa using h
  refine ⟨hdiam, ?_⟩
  rw [show min (4 : ℚ) (6 - 4) = (2 : ℕ) by norm_num,
    show (4 : ℚ) - 1 = (3 : ℕ) by norm_num, Nat.ceil_div_eq_add_sub_one_div]

end DualityAndGeneralDiameter

/-! ### 4. Girth of Generalized Grassmann Graphs -/

section Girth

/-- **Girth of generalized Grassmann graphs**: over any finite
field `F`, whenever `S ⊆ Finset.range k`, `S.Nonempty`, and `2 * k - S.max' hS_ne ≤ n`, the
generalized Grassmann graph `genGrassmannGraph F n k S` contains a triangle and has girth `3`. -/
theorem girth_genGrassmannGraph {F : Type*} [Field F] [Finite F]
    {n k : ℕ} {S : Finset ℕ} (hS_sub : S ⊆ Finset.range k) (hS_ne : S.Nonempty)
    (hn_ge : 2 * k - S.max' hS_ne ≤ n) :
    (genGrassmannGraph F n k S).girth = 3 := by
  let : Fintype F := Fintype.ofFinite F
  let s := S.max' hS_ne
  have hs_mem : s ∈ S := Finset.max'_mem S hS_ne
  have hs_lt : s < k := Finset.mem_range.mp (hS_sub hs_mem)
  have hk_le_n : k ≤ n := by omega
  have htri : ∀ {n0 k0 s0 : ℕ} (h2k0 : 2 * k0 ≤ n0) (hs0_lt : s0 < k0) {S0 : Finset ℕ}
      (hs0_mem : s0 ∈ S0), (genGrassmannGraph F n0 k0 S0).girth = 3 := by
    intro n0 k0 s0 h2k0 hs0_lt S0 hs0_mem
    obtain ⟨v0, -, hv0⟩ := Submodule.exists_le_and_finrank_eq (⊤ : Submodule F (Fin n0 → F))
      (h := k0) (by rw [finrank_top, Module.finrank_fin_fun]; omega)
    obtain ⟨w0, hw0, hvw_inf⟩ := Submodule.exists_finrank_eq_and_finrank_inf_eq v0
      (h := s0) (k := k0) (by rw [hv0]; exact hs0_lt.le) hs0_lt.le
      (by rw [hv0, Module.finrank_fin_fun]; omega)
    have hvw_inf' : Module.finrank F ↥(v0 ⊓ w0) = s0 := by rwa [inf_comm]
    obtain ⟨u0, hu0, hvu_inf, hwu_inf⟩ :=
      exists_kSpace_inter_eq_of_le h2k0 hs0_lt.le hv0 hw0 hvw_inf'.ge
    let v : {W : Submodule F (Fin n0 → F) // Module.finrank F W = k0} := ⟨v0, hv0⟩
    let w : {W : Submodule F (Fin n0 → F) // Module.finrank F W = k0} := ⟨w0, hw0⟩
    let u : {W : Submodule F (Fin n0 → F) // Module.finrank F W = k0} := ⟨u0, hu0⟩
    have hne_vw : v ≠ w := fun heq ↦ by
      have h1 : v0 = w0 := congrArg Subtype.val heq
      rw [h1, inf_idem, hw0] at hvw_inf'; omega
    have hne_wu : w ≠ u := fun heq ↦ by
      have h1 : w0 = u0 := congrArg Subtype.val heq
      rw [h1, inf_idem, hu0] at hwu_inf; omega
    have hne_uv : u ≠ v := fun heq ↦ by
      have h1 : u0 = v0 := congrArg Subtype.val heq
      rw [h1, inf_idem, hv0] at hvu_inf; omega
    have hvw : (genGrassmannGraph F n0 k0 S0).Adj v w := ⟨hne_vw, hvw_inf' ▸ hs0_mem⟩
    have hwu : (genGrassmannGraph F n0 k0 S0).Adj w u := ⟨hne_wu, hwu_inf ▸ hs0_mem⟩
    have huv : (genGrassmannGraph F n0 k0 S0).Adj u v :=
      ⟨hne_uv, by rw [inf_comm]; exact hvu_inf ▸ hs0_mem⟩
    let cyc : (genGrassmannGraph F n0 k0 S0).Walk v v :=
      Walk.cons hvw (.cons hwu (.cons huv .nil))
    have hcyc : cyc.IsCycle := by
      rw [Walk.cons_isCycle_iff]
      refine ⟨?_, ?_⟩
      · rw [Walk.cons_isPath_iff]
        refine ⟨huv.isPath_toWalk, ?_⟩
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false, not_or]
        exact ⟨hne_wu, hne_vw.symm⟩
      · simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons,
          List.not_mem_nil, or_false, not_or]
        refine ⟨?_, ?_⟩
        · intro heq
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨_, h⟩ | ⟨h, _⟩
          · exact hne_wu h
          · exact hne_uv h.symm
        · intro heq
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h, _⟩ | ⟨_, h⟩
          · exact hne_uv h.symm
          · exact hne_wu h
    have hle : (genGrassmannGraph F n0 k0 S0).girth ≤ 3 := hcyc.girth_le_length
    have hge : 3 ≤ (genGrassmannGraph F n0 k0 S0).girth :=
      SimpleGraph.three_le_girth (SimpleGraph.not_isAcyclic_iff_exists_isCycle.mpr ⟨v, cyc, hcyc⟩)
    exact le_antisymm hle hge
  by_cases h2k : 2 * k ≤ n
  · exact htri h2k hs_lt hs_mem
  · have hn_lt : n < 2 * k := lt_of_not_ge h2k
    have hiso := genGrassmannGraphDualIso F hk_le_n S
    rw [SimpleGraph.Iso.girth_eq hiso]
    have hs_ge : 2 * k - n ≤ s := by omega
    have hs'_mem : s + n - 2 * k ∈
        (S.filter (fun x ↦ 2 * k - n ≤ x)).image (fun x ↦ x + n - 2 * k) :=
      Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨hs_mem, hs_ge⟩, rfl⟩
    have hs'_lt : s + n - 2 * k < n - k := by omega
    exact htri (by omega) hs'_lt hs'_mem

/-- **Erratum counterexample for  (acyclic when `n < 2 * k - max S`)**:
for `F = ZMod 2`, `n = 3`, `k = 2`, `S = {0}`, we have `n = 3 < 4 = 2 * 2 - 0` and every two
distinct `2`-subspaces of `Fin 3 → ZMod 2` intersect in dimension at least `1 ∉ {0}`, so
`genGrassmannGraph (ZMod 2) 3 2 {0}` is edgeless (`⊥`) and has girth `0`. -/
theorem girth_genGrassmannGraph_errata_acyclic :
    (genGrassmannGraph (ZMod 2) 3 2 {0}).girth = 0 := by
  have hbot : genGrassmannGraph (ZMod 2) 3 2 {0} = ⊥ := by
    ext U W
    simp only [genGrassmannGraph_adj, Finset.mem_singleton, bot_adj, iff_false, not_and]
    intro _ h0
    have hge := dotForm_finrank_inf_ge U.1 W.1 U.2 W.2
    omega
  rw [hbot, SimpleGraph.girth_bot]

end Girth

end Papers.arxiv_2302_07757
