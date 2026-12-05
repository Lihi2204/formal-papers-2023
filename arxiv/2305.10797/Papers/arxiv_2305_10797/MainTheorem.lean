module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jozef Chaber, Roman Pol, "A remark on
   Fremlin-Miller theorem concerning the Menger property and Michael concentrated sets",
   arXiv:2305.10797, https://arxiv.org/abs/2305.10797v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_10797.MengerFremlinMiller
public import Papers.arxiv_2305_10797.MichaelConcentration
public import Papers.arxiv_2305_10797.PolishPerfectImages
public import Mathlib.Topology.MetricSpace.Polish

import PaperLib.SetTheory.Descriptive.BaireCompactBox
import PaperLib.Topology.Metrizable.HilbertCube
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Nat.Find

universe u v

/-!
# Main Theorem of Chaber--Pol (`arXiv:2305.10797`)

Formalizes the main theorem of J. Chaber and R. Pol, *A remark on Fremlin--Miller theorem
concerning the Menger property and Michael concentrated sets* (`arXiv:2305.10797`), together with
its inductive product Menger lemma, both cardinality cases ($\mathfrak{b} < \mathfrak{d}$ and
$\mathfrak{b} = \mathfrak{d}$), and a Baire-space non-vacuity witness, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2305_10797.isMengerSpace_iUnion_of_mk_lt_boundingNumber`: a union of strictly
  fewer than $\mathfrak{b}$ Menger subspaces of a second-countable space has the Menger property.
- `Papers.arxiv_2305_10797.isMengerSpace_prod_fin_power_of_concentration`: inductive proof on $m$
  that $L \times M^m$ has the Menger property whenever $|L| < \mathfrak{d}$ and $M = Q \cup B$
  satisfies the constant-coordinate hyperplane Michael concentration property under
  $\mathfrak{b} = \mathfrak{d}$.
- `Papers.arxiv_2305_10797.exists_subset_all_finite_powers_menger_not_subset_isSigmaCompact`:
  main theorem of Chaber--Pol (`arXiv:2305.10797`): in every nonempty completely metrizable,
  separable space $X$ without any compact set with nonempty interior, there exists $M \subseteq X$
  all of whose finite powers have the Menger property while $M$ is not contained in any
  $\sigma$-compact subset of $X$.
- `Papers.arxiv_2305_10797.exists_subset_all_finite_powers_menger_not_subset_isSigmaCompact_baire`
  : non-vacuity instantiation on Baire space $\mathbb{N}^{\mathbb{N}}$.

## Source correspondence

- `main.tex` (`arXiv:2305.10797v1`), lines 57--62 (Theorem),
  lines 85--96 (Case $\mathfrak{b} < \mathfrak{d}$), lines 97--141
  (Case $\mathfrak{b} = \mathfrak{d}$ and inductive Menger property of $L \times M^m$),
  and lines 180--182 (conclusion).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2305_10797

open Filter Set Topology

/-! ### Constant-coordinate hyperplanes and unions of $< \mathfrak{b}$ Menger subspaces -/

section HyperplanesAndUnions

/-- A constant-coordinate hyperplane `{w : Fin (m + 1) → M | w k = c}` is homeomorphic to
`Fin m → M`. -/
private def homeomorphHyperplaneConst {M : Type*} [TopologicalSpace M] {m : ℕ}
    (k : Fin (m + 1)) (c : M) :
    {w : Fin (m + 1) → M | w k = c} ≃ₜ (Fin m → M) where
  toFun w := Fin.removeNth k w.1
  invFun u := ⟨Fin.insertNth (α := fun _ ↦ M) k c u,
    Fin.insertNth_apply_same (α := fun _ ↦ M) k c u⟩
  left_inv w := by
    ext i
    by_cases hik : i = k
    · subst hik
      simp [Fin.insertNth_apply_same, w.2.symm]
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
      simp [Fin.insertNth_apply_succAbove, Fin.removeNth_apply]
  right_inv u := by
    ext j
    exact Fin.insertNth_apply_succAbove (α := fun _ ↦ M) k c u j
  continuous_toFun :=
    (continuous_pi fun i ↦ continuous_apply (k.succAbove i)).comp continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_)
      fun u ↦ Fin.insertNth_apply_same (α := fun _ ↦ M) k c u
    rcases eq_or_ne i k with rfl | hne
    · simp only [Fin.insertNth_apply_same]
      exact continuous_const
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
      simp only [Fin.insertNth_apply_succAbove]
      exact continuous_apply j

/-- A union of strictly fewer than $\mathfrak{b}$ Menger subspaces of a second-countable space
has the Menger property. -/
theorem isMengerSpace_iUnion_of_mk_lt_boundingNumber {Y : Type u} [TopologicalSpace Y]
    [SecondCountableTopology Y] {ι : Type v}
    {A : ι → Set Y} (hι : Cardinal.mk ι < Cardinal.lift.{v} Cardinal.boundingNumber)
    (hA : ∀ i : ι, Topology.IsMengerSpace (A i)) :
    Topology.IsMengerSpace (⋃ i : ι, A i : Set Y) := by
  classical
  rw [isMengerSpace_iff]
  intro 𝒰 h𝒰
  rcases isEmpty_or_nonempty (⋃ i : ι, A i : Set Y) with hempty | hne
  · refine ⟨fun _ ↦ ∅, fun _ ↦ ⟨empty_subset _, finite_empty⟩, ?_⟩
    ext x
    exact False.elim (hempty.false x)
  · have hcnt_sub : ∀ n : ℕ, ∃ 𝒞 : Set (Set (⋃ i : ι, A i)),
        𝒞 ⊆ 𝒰 n ∧ 𝒞.Countable ∧ ⋃₀ 𝒞 = univ := by
      intro n
      obtain ⟨𝒞, h𝒞_sub, h𝒞_cnt, h𝒞_cov⟩ :=
        isLindelof_univ.elim_countable_subcover_image
          (fun U (hU : U ∈ 𝒰 n) ↦ (h𝒰 n).1 U hU) (by rw [← sUnion_eq_biUnion, (h𝒰 n).2])
      exact ⟨𝒞, h𝒞_sub, h𝒞_cnt, univ_subset_iff.mp (by rwa [sUnion_eq_biUnion])⟩
    choose 𝒞 h𝒞_sub h𝒞_cnt h𝒞_cov using hcnt_sub
    have h𝒞_ne : ∀ n : ℕ, Nonempty (𝒞 n) := by
      intro n
      obtain ⟨y₀⟩ := hne
      have hy₀ : y₀ ∈ ⋃₀ 𝒞 n := by rw [h𝒞_cov n]; trivial
      obtain ⟨U, hU, _⟩ := mem_sUnion.mp hy₀
      exact ⟨⟨U, hU⟩⟩
    have henum : ∀ n : ℕ, ∃ e : ℕ → 𝒞 n, Function.Surjective e := fun n ↦
      have : Countable (𝒞 n) := (h𝒞_cnt n).to_subtype
      have := h𝒞_ne n
      exists_surjective_nat (𝒞 n)
    choose e he using henum
    let res : ∀ i : ι, Set (⋃ j : ι, A j) → Set (A i) := fun i U ↦
      Set.inclusion (subset_iUnion A i) ⁻¹' U
    have hshift : ∀ (i : ι) (s : ℕ), ∃ h : ℕ → ℕ,
        ∀ x : A i, ∃ m : ℕ, ∃ k ≤ h m, x ∈ res i (e (m + s) k).1 := by
      intro i s
      have hcov_i : ∀ m : ℕ,
          (∀ U ∈ res i '' 𝒞 (m + s), IsOpen U) ∧ ⋃₀ (res i '' 𝒞 (m + s)) = univ := by
        intro m
        refine ⟨?_, ?_⟩
        · rintro _ ⟨U, hU, hUV⟩
          subst hUV
          exact ((h𝒰 (m + s)).1 U (h𝒞_sub (m + s) hU)).preimage
            (continuous_inclusion (subset_iUnion A i))
        · rw [sUnion_image, ← preimage_sUnion, h𝒞_cov (m + s), preimage_univ]
      obtain ⟨𝒲, h𝒲_sub, h𝒲_cov⟩ :=
        isMengerSpace_iff.mp (hA i) (fun m ↦ res i '' 𝒞 (m + s)) hcov_i
      have hex_bound : ∀ m : ℕ, ∃ N : ℕ, ∀ V ∈ 𝒲 m, ∃ k ≤ N, res i (e (m + s) k).1 = V := by
        intro m
        have hfin : (𝒲 m).Finite := (h𝒲_sub m).2
        have hex_k : ∀ V : 𝒲 m, ∃ k : ℕ, res i (e (m + s) k).1 = V.1 := by
          intro V
          obtain ⟨U, hU, hUV⟩ := (h𝒲_sub m).1 V.2
          obtain ⟨k, hk⟩ := he (m + s) ⟨U, hU⟩
          exact ⟨k, by rw [hk]; exact hUV⟩
        choose k hk using hex_k
        refine ⟨hfin.toFinset.sup (fun V ↦ if hV : V ∈ 𝒲 m then k ⟨V, hV⟩ else 0), ?_⟩
        intro V hV
        refine ⟨k ⟨V, hV⟩, ?_, hk ⟨V, hV⟩⟩
        have hmem : V ∈ hfin.toFinset := hfin.mem_toFinset.mpr hV
        have hle := Finset.le_sup (f := fun W ↦ if hW : W ∈ 𝒲 m then k ⟨W, hW⟩ else 0) hmem
        simpa [hV] using hle
      choose h hh using hex_bound
      refine ⟨h, fun x ↦ ?_⟩
      have hx : x ∈ ⋃ m, ⋃₀ 𝒲 m := by rw [h𝒲_cov]; trivial
      obtain ⟨m, V, hV, hxV⟩ := mem_iUnion.mp hx
      obtain ⟨k, hk_le, hVk⟩ := hh m V hV
      exact ⟨m, k, hk_le, hVk.symm ▸ hxV⟩
    choose h hh using hshift
    let f : ι → (ℕ → ℕ) := fun i n ↦
      (Finset.range (n + 1)).sup (fun s ↦ h i s (n - s))
    obtain ⟨g, hg⟩ :=
      Cardinal.exists_eventually_le_of_mk_lt_boundingNumber f hι
    refine ⟨fun n ↦ (fun k : Fin (g n + 1) ↦ (e n k).1) '' univ, fun n ↦ ⟨?_, ?_⟩, ?_⟩
    · rintro _ ⟨k, _, rfl⟩
      exact h𝒞_sub n (e n k).2
    · exact finite_univ.image _
    · apply eq_univ_of_forall fun x ↦ ?_
      obtain ⟨i, hxi⟩ := mem_iUnion.mp x.2
      have hgi := hg i
      rw [Filter.eventually_atTop] at hgi
      obtain ⟨N, hN⟩ := hgi
      obtain ⟨m, k, hk_le, hxk⟩ := hh i N ⟨x.1, hxi⟩
      let n := m + N
      have hNn : N ≤ n := Nat.le_add_left N m
      have hf_le : h i N (n - N) ≤ f i n :=
        Finset.le_sup (f := fun s ↦ h i s (n - s))
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hNn))
      have hk_lt : k < g n + 1 := by
        have hmn : n - N = m := Nat.add_sub_cancel m N
        rw [hmn] at hf_le
        exact Nat.lt_succ_of_le (le_trans hk_le (le_trans hf_le (hN n hNn)))
      refine mem_iUnion.mpr ⟨n, mem_sUnion.mpr ⟨(e n k).1, ?_, hxk⟩⟩
      exact ⟨⟨k, hk_lt⟩, mem_univ _, rfl⟩

end HyperplanesAndUnions

/-! ### Inductive Menger property of $L \times M^m$ for Michael concentrated sets -/

section InductiveProductMenger

/-- Under $\mathfrak{b} = \mathfrak{d}$, if $M = Q \cup B \subseteq X$ has the constant-coordinate
hyperplane concentration property with $Q$ countable, then for every $m : \mathbb{N}$ and every
second-countable space $L : \mathrm{Type}\ v$ with
`#L < Cardinal.lift.{v} Cardinal.dominatingNumber`, the product
$L \times (\mathrm{Fin}\ m \to M)$ has the Menger property. -/
theorem isMengerSpace_prod_fin_power_of_concentration
    {X : Type u} [TopologicalSpace X] [SecondCountableTopology X]
    (hbd : Cardinal.boundingNumber = Cardinal.dominatingNumber)
    {Q B : Set X} (hQ_cnt : Q.Countable)
    (hconc : ∀ (m : ℕ) (ℋ : Set (Set (Fin m → X))),
      (∀ U ∈ ℋ, IsGδ U ∧ {w : Fin m → X | ∀ i, w i ∈ Q} ⊆ U) →
      Cardinal.mk ℋ < Cardinal.lift.{u} Cardinal.dominatingNumber →
      ∃ (ι : Type) (P : ι → Set (Fin m → X)),
        Cardinal.mk ι < Cardinal.dominatingNumber ∧
        (Set.pi univ fun _ : Fin m ↦ (Q ∪ B : Set X)) \ ⋂₀ ℋ ⊆ ⋃ i, P i ∧
        ∀ i : ι, ∃ (k : Fin m) (c : ↥(Q ∪ B : Set X)), P i = {w : Fin m → X | w k = c.1}) :
    ∀ (m : ℕ) (L : Type v) [TopologicalSpace L] [SecondCountableTopology L],
      Cardinal.mk L < Cardinal.lift.{v} Cardinal.dominatingNumber →
      Topology.IsMengerSpace (L × (Fin m → ↥(Q ∪ B : Set X))) := by
  classical
  let M : Set X := Q ∪ B
  intro m
  induction m with
  | zero =>
    intro L _ _ hL
    let e₀ : (L × (Fin 0 → M)) ≃ₜ L :=
      { toFun := Prod.fst
        invFun := fun l ↦ (l, Fin.elim0)
        left_inv := fun p ↦ Prod.ext rfl (funext fun i ↦ i.elim0)
        right_inv := fun _ ↦ rfl
        continuous_toFun := continuous_fst
        continuous_invFun := continuous_id.prodMk continuous_const }
    exact Homeomorph.isMengerSpace e₀.symm (isMengerSpace_of_mk_lt_dominatingNumber hL)
  | succ m ih =>
    intro L _ _ hL
    rw [isMengerSpace_iff]
    intro 𝒰 h𝒰
    let Q_M : Set M := {y : M | y.1 ∈ Q}
    have hQM_cnt : Q_M.Countable := by
      have : Countable Q := hQ_cnt.to_subtype
      have heq : Set.range (fun q : Q ↦ (⟨q.1, Or.inl q.2⟩ : M)) = Q_M := by
        ext y
        simp only [mem_range, mem_ofPred_eq, Q_M]
        exact ⟨by rintro ⟨q, rfl⟩; exact q.2, fun hy ↦ ⟨⟨y.1, hy⟩, rfl⟩⟩
      rw [← heq]
      exact Set.countable_range _
    let QPow := Fin (m + 1) → Q_M
    have hQPow_cnt : Countable QPow := by
      have : Countable Q_M := hQM_cnt.to_subtype
      infer_instance
    let slice : QPow → Set (L × (Fin (m + 1) → M)) := fun q ↦
      {p | p.2 = fun i ↦ (q i : M)}
    have hslice_menger : ∀ q : QPow, Topology.IsMengerSpace (slice q) := by
      intro q
      let e_q : slice q ≃ₜ L :=
        { toFun := fun p ↦ p.1.1
          invFun := fun l ↦ ⟨(l, fun i ↦ (q i : M)), rfl⟩
          left_inv := fun p ↦ Subtype.ext (Prod.ext rfl p.2.symm)
          right_inv := fun _ ↦ rfl
          continuous_toFun := continuous_fst.comp continuous_subtype_val
          continuous_invFun := Continuous.subtype_mk (continuous_id.prodMk continuous_const) _ }
      exact Homeomorph.isMengerSpace e_q.symm (isMengerSpace_of_mk_lt_dominatingNumber hL)
    have hunion_menger :
        Topology.IsMengerSpace (⋃ q : QPow, slice q : Set (L × (Fin (m + 1) → M))) := by
      have hcard : Cardinal.mk QPow < Cardinal.lift.{u} Cardinal.boundingNumber := by
        rw [hbd]
        have h_aleph0_lt :
            Cardinal.aleph0.{u} < Cardinal.lift.{u} Cardinal.dominatingNumber := by
          simpa only [Cardinal.lift_aleph0] using
            Cardinal.lift_lt.{0, u}.mpr
              (Cardinal.aleph0_lt_boundingNumber.trans_le
                Cardinal.boundingNumber_le_dominatingNumber)
        exact lt_of_le_of_lt Cardinal.mk_le_aleph0 h_aleph0_lt
      exact isMengerSpace_iUnion_of_mk_lt_boundingNumber hcard hslice_menger
    let valEven : (⋃ q : QPow, slice q) → L × (Fin (m + 1) → M) := Subtype.val
    have hcov_even : ∀ n : ℕ,
        (∀ U ∈ (fun U ↦ valEven ⁻¹' U) '' 𝒰 (2 * n), IsOpen U) ∧
        ⋃₀ ((fun U ↦ valEven ⁻¹' U) '' 𝒰 (2 * n)) = univ := by
      intro n
      refine ⟨?_, ?_⟩
      · rintro _ ⟨U, hU, hUV⟩
        subst hUV
        exact ((h𝒰 (2 * n)).1 U hU).preimage continuous_subtype_val
      · rw [sUnion_image, ← preimage_sUnion, (h𝒰 (2 * n)).2, preimage_univ]
    obtain ⟨𝒱_even, h𝒱_even, hcov_even_u⟩ :=
      isMengerSpace_iff.mp hunion_menger
        (fun n ↦ (fun U ↦ valEven ⁻¹' U) '' 𝒰 (2 * n)) hcov_even
    let pickEven : ∀ n, Set (⋃ q : QPow, slice q) → Set (L × (Fin (m + 1) → M)) := fun n V ↦
      if hV : V ∈ (fun U ↦ Subtype.val ⁻¹' U) '' 𝒰 (2 * n) then Classical.choose hV else univ
    have hpickEven_spec : ∀ n {V} (hV : V ∈ 𝒱_even n),
        pickEven n V ∈ 𝒰 (2 * n) ∧ Subtype.val ⁻¹' pickEven n V = V := by
      intro n V hV
      have hmem : V ∈ (fun U ↦ Subtype.val ⁻¹' U) '' 𝒰 (2 * n) := (h𝒱_even n).1 hV
      simp only [pickEven, hmem, ↓reduceDIte]
      exact Classical.choose_spec hmem
    let ℱ_even : ℕ → Set (Set (L × (Fin (m + 1) → M))) := fun n ↦
      (fun V ↦ pickEven n V) '' 𝒱_even n
    let W : Set (L × (Fin (m + 1) → M)) := ⋃ n, ⋃₀ ℱ_even n
    have hW_open : IsOpen W :=
      isOpen_iUnion fun n ↦ isOpen_sUnion fun U ⟨V, hV, hVU⟩ ↦
        hVU ▸ (h𝒰 (2 * n)).1 _ (hpickEven_spec n hV).1
    have hW_cov_Q : ∀ (l : L) (w : Fin (m + 1) → M), (∀ i, (w i).1 ∈ Q) → (l, w) ∈ W := by
      intro l w hwQ
      let q : QPow := fun i ↦ ⟨w i, hwQ i⟩
      have hmem_union : (l, w) ∈ ⋃ q' : QPow, slice q' :=
        mem_iUnion.mpr ⟨q, rfl⟩
      have hx_cov : (⟨(l, w), hmem_union⟩ : ⋃ q' : QPow, slice q') ∈ ⋃ n, ⋃₀ 𝒱_even n := by
        rw [hcov_even_u]
        trivial
      obtain ⟨n, V, hV, hxV⟩ := mem_iUnion.mp hx_cov
      refine mem_iUnion.mpr ⟨n, mem_sUnion.mpr ⟨pickEven n V, ⟨V, hV, rfl⟩, ?_⟩⟩
      have hpre := (hpickEven_spec n hV).2
      change (⟨(l, w), hmem_union⟩ : ⋃ q' : QPow, slice q') ∈ Subtype.val ⁻¹' pickEven n V
      rw [hpre]
      exact hxV
    let emb : (Fin (m + 1) → M) → (Fin (m + 1) → X) := fun w i ↦ (w i).1
    have hemb_emb : IsEmbedding emb := IsEmbedding.piMap fun _ ↦ IsEmbedding.subtypeVal
    have hslice_open : ∀ l : L, ∃ O : Set (Fin (m + 1) → X),
        IsOpen O ∧ emb ⁻¹' O = {w : Fin (m + 1) → M | (l, w) ∈ W} := by
      intro l
      have hopen_l : IsOpen {w : Fin (m + 1) → M | (l, w) ∈ W} :=
        hW_open.preimage (continuous_const.prodMk continuous_id)
      exact hemb_emb.isInducing.isOpen_iff.mp hopen_l
    choose O hO_open hO_pre using hslice_open
    let ℋ : Set (Set (Fin (m + 1) → X)) := Set.range O
    have hℋ_prop : ∀ U ∈ ℋ, IsGδ U ∧ {w : Fin (m + 1) → X | ∀ i, w i ∈ Q} ⊆ U := by
      rintro _ ⟨l, rfl⟩
      refine ⟨(hO_open l).isGδ, fun w hwQ ↦ ?_⟩
      let wM : Fin (m + 1) → M := fun i ↦ ⟨w i, Or.inl (hwQ i)⟩
      have hwM_mem : wM ∈ emb ⁻¹' O l := by
        rw [hO_pre l]
        exact hW_cov_Q l wM hwQ
      exact hwM_mem
    have hℋ_mk : Cardinal.mk ℋ < Cardinal.lift.{u} Cardinal.dominatingNumber := by
      have hlt : Cardinal.lift.{v, u} (Cardinal.mk ℋ) <
          Cardinal.lift.{v, u} (Cardinal.lift.{u, 0} Cardinal.dominatingNumber) := by
        calc Cardinal.lift.{v, u} (Cardinal.mk ℋ)
            ≤ Cardinal.lift.{u, v} (Cardinal.mk L) := Cardinal.mk_range_le_lift
          _ < Cardinal.lift.{u, v} (Cardinal.lift.{v, 0} Cardinal.dominatingNumber) :=
              Cardinal.lift_lt.mpr hL
          _ = Cardinal.lift.{v, u} (Cardinal.lift.{u, 0} Cardinal.dominatingNumber) := by
              rw [Cardinal.lift_lift, Cardinal.lift_lift]
      exact Cardinal.lift_lt.mp hlt
    obtain ⟨ι, P, hι_mk, hP_cov, hP_hyp⟩ := hconc (m + 1) ℋ hℋ_prop hℋ_mk
    let Y_i : ι → Set (L × (Fin (m + 1) → M)) := fun i ↦
      {p | emb p.2 ∈ P i}
    have hYi_menger : ∀ i : ι, Topology.IsMengerSpace (Y_i i) := by
      intro i
      obtain ⟨k, c, hPi⟩ := hP_hyp i
      let e_i : Y_i i ≃ₜ (L × (Fin m → M)) :=
        (Homeomorph.setCongr (by ext p; simp [Y_i])).trans
          ((Homeomorph.Set.prod (univ : Set L) {w : Fin (m + 1) → M | emb w ∈ P i}).trans
            ((Homeomorph.Set.univ L).prodCongr
              ((Homeomorph.setCongr (by
                ext w
                simp only [hPi, emb, Subtype.ext_iff]
                rfl)).trans
                (homeomorphHyperplaneConst k c))))
      exact Homeomorph.isMengerSpace e_i.symm (ih L hL)
    have hι_lt_b : Cardinal.mk ι < Cardinal.lift.{0} Cardinal.boundingNumber := by
      rw [hbd, Cardinal.lift_uzero]
      exact hι_mk
    have hrest_menger :
        Topology.IsMengerSpace (⋃ i : ι, Y_i i : Set (L × (Fin (m + 1) → M))) :=
      isMengerSpace_iUnion_of_mk_lt_boundingNumber hι_lt_b hYi_menger
    let valOdd : (⋃ i : ι, Y_i i) → L × (Fin (m + 1) → M) := Subtype.val
    have hcov_odd : ∀ n : ℕ,
        (∀ U ∈ (fun U ↦ valOdd ⁻¹' U) '' 𝒰 (2 * n + 1), IsOpen U) ∧
        ⋃₀ ((fun U ↦ valOdd ⁻¹' U) '' 𝒰 (2 * n + 1)) = univ := by
      intro n
      refine ⟨?_, ?_⟩
      · rintro _ ⟨U, hU, hUV⟩
        subst hUV
        exact ((h𝒰 (2 * n + 1)).1 U hU).preimage continuous_subtype_val
      · rw [sUnion_image, ← preimage_sUnion, (h𝒰 (2 * n + 1)).2, preimage_univ]
    obtain ⟨𝒱_odd, h𝒱_odd, hcov_odd_u⟩ :=
      isMengerSpace_iff.mp hrest_menger
        (fun n ↦ (fun U ↦ valOdd ⁻¹' U) '' 𝒰 (2 * n + 1)) hcov_odd
    let pickOdd : ∀ n, Set (⋃ i : ι, Y_i i) → Set (L × (Fin (m + 1) → M)) := fun n V ↦
      if hV : V ∈ (fun U ↦ Subtype.val ⁻¹' U) '' 𝒰 (2 * n + 1) then Classical.choose hV else univ
    have hpickOdd_spec : ∀ n {V} (hV : V ∈ 𝒱_odd n),
        pickOdd n V ∈ 𝒰 (2 * n + 1) ∧ Subtype.val ⁻¹' pickOdd n V = V := by
      intro n V hV
      have hmem : V ∈ (fun U ↦ Subtype.val ⁻¹' U) '' 𝒰 (2 * n + 1) := (h𝒱_odd n).1 hV
      simp only [pickOdd, hmem, ↓reduceDIte]
      exact Classical.choose_spec hmem
    let ℱ_odd : ℕ → Set (Set (L × (Fin (m + 1) → M))) := fun n ↦
      (fun V ↦ pickOdd n V) '' 𝒱_odd n
    let 𝒱 : ℕ → Set (Set (L × (Fin (m + 1) → M))) := fun r ↦
      if Even r then ℱ_even (r / 2) else ℱ_odd (r / 2)
    refine ⟨𝒱, fun r ↦ ?_, ?_⟩
    · dsimp only [𝒱]
      split_ifs with hr
      · obtain ⟨n, rfl⟩ := hr
        have hdiv : (n + n) / 2 = n := by omega
        have hmul : 2 * n = n + n := by omega
        rw [hdiv, ← hmul]
        refine ⟨?_, (h𝒱_even n).2.image _⟩
        rintro _ ⟨V, hV, rfl⟩
        exact (hpickEven_spec n hV).1
      · obtain ⟨n, rfl⟩ := Nat.not_even_iff_odd.mp hr
        have hdiv : (2 * n + 1) / 2 = n := by omega
        rw [hdiv]
        refine ⟨?_, (h𝒱_odd n).2.image _⟩
        rintro _ ⟨V, hV, rfl⟩
        exact (hpickOdd_spec n hV).1
    · apply eq_univ_of_forall fun p ↦ ?_
      by_cases hpW : p ∈ W
      · obtain ⟨n, U, hU, hpU⟩ := mem_iUnion.mp hpW
        refine mem_iUnion.mpr ⟨2 * n, mem_sUnion.mpr ⟨U, ?_, hpU⟩⟩
        have hev : Even (2 * n) := even_two_mul n
        have hdiv : (2 * n) / 2 = n := by omega
        simp [𝒱, hev, hdiv, hU]
      · have hp_not_O : emb p.2 ∉ O p.1 := by
          intro hO
          have hmem : p.2 ∈ emb ⁻¹' O p.1 := hO
          rw [hO_pre p.1] at hmem
          exact hpW hmem
        have hp_diff : emb p.2 ∈ (Set.pi univ fun _ : Fin (m + 1) ↦ M) \ ⋂₀ ℋ := by
          refine ⟨fun j _ ↦ (p.2 j).2, fun hInter ↦ hp_not_O (hInter (O p.1) ⟨p.1, rfl⟩)⟩
        obtain ⟨i, hpi⟩ := mem_iUnion.mp (hP_cov hp_diff)
        have hp_union : p ∈ ⋃ j : ι, Y_i j := mem_iUnion.mpr ⟨i, hpi⟩
        have hp_cov : (⟨p, hp_union⟩ : ⋃ j : ι, Y_i j) ∈ ⋃ n, ⋃₀ 𝒱_odd n := by
          rw [hcov_odd_u]
          trivial
        obtain ⟨n, V, hV, hpV⟩ := mem_iUnion.mp hp_cov
        refine mem_iUnion.mpr ⟨2 * n + 1, mem_sUnion.mpr ⟨pickOdd n V, ?_, ?_⟩⟩
        · have hodd : ¬ Even (2 * n + 1) := Nat.not_even_iff_odd.mpr ⟨n, rfl⟩
          have hdiv : (2 * n + 1) / 2 = n := by omega
          simp only [𝒱, hodd, ↓reduceIte, hdiv]
          exact ⟨V, hV, rfl⟩
        · have hpre := (hpickOdd_spec n hV).2
          change (⟨p, hp_union⟩ : ⋃ j : ι, Y_i j) ∈ Subtype.val ⁻¹' pickOdd n V
          rw [hpre]
          exact hpV

end InductiveProductMenger

/-! ### Main Theorem of Chaber--Pol (`arXiv:2305.10797`) -/

section MainTheorem

/-- **Main Theorem (Chaber--Pol, `arXiv:2305.10797`)**: in every nonempty completely metrizable,
separable space $X$ without any compact set with nonempty interior, there is a subset
$M \subseteq X$ all of whose finite powers have the Menger property, while $M$ is not contained in
any $\sigma$-compact subset of $X$. -/
theorem exists_subset_all_finite_powers_menger_not_subset_isSigmaCompact
    {X : Type u} [TopologicalSpace X] [TopologicalSpace.IsCompletelyMetrizableSpace X]
    [TopologicalSpace.SeparableSpace X] [Nonempty X]
    (hno_int : ∀ K : Set X, IsCompact K → interior K = ∅) :
    ∃ M : Set X,
      (∀ m : ℕ, Topology.IsMengerSpace (Fin m → M)) ∧
      ∀ F : Set X, IsSigmaCompact F → ¬ M ⊆ F := by
  classical
  have : SecondCountableTopology X :=
    TopologicalSpace.secondCountable_of_separable_metrizable X
  have : PolishSpace X := PolishSpace.mk
  obtain ⟨f, hf_prop, hf_surj⟩ := exists_isProperMap_surjective_baire hno_int
  rcases lt_or_eq_of_le Cardinal.boundingNumber_le_dominatingNumber with hlt | hbd
  · -- Case 1: `b < d`
    obtain ⟨B, hB_unb, hB_card⟩ := Cardinal.exists_not_isEventuallyBoundedSeq_card_eq_boundingNumber
    let M : Set X := f '' B
    have hM_card : Cardinal.mk M < Cardinal.lift.{u} Cardinal.dominatingNumber := by
      calc Cardinal.mk M
          = Cardinal.lift.{0, u} (Cardinal.mk M) := (Cardinal.lift_uzero _).symm
        _ ≤ Cardinal.lift.{u, 0} (Cardinal.mk B) := Cardinal.mk_image_le_lift
        _ = Cardinal.lift.{u, 0} Cardinal.boundingNumber := by rw [hB_card]
        _ < Cardinal.lift.{u, 0} Cardinal.dominatingNumber := Cardinal.lift_lt.mpr hlt
    have h_aleph0_lt_d : Cardinal.aleph0.{u} < Cardinal.lift.{u} Cardinal.dominatingNumber := by
      simpa only [Cardinal.lift_aleph0] using
        Cardinal.lift_lt.mpr (Cardinal.aleph0_lt_boundingNumber.trans hlt)
    refine ⟨M, fun m ↦ ?_, fun F hF hMF ↦ ?_⟩
    · have hpow_lt : Cardinal.mk (Fin m → M) < Cardinal.lift.{u} Cardinal.dominatingNumber := by
        rw [Cardinal.mk_pi]
        calc Cardinal.prod (fun _ : Fin m ↦ Cardinal.mk M)
            ≤ Cardinal.prod (fun _ : Fin m ↦ max (Cardinal.mk M) Cardinal.aleph0.{u}) :=
              Cardinal.prod_le_prod _ _ fun _ ↦ le_max_left _ _
          _ = (max (Cardinal.mk M) Cardinal.aleph0.{u}) ^ m := by
              rw [Cardinal.prod_const, Cardinal.mk_fintype (α := Fin m), Fintype.card_fin]
              simp only [Cardinal.lift_uzero, Cardinal.lift_natCast, Cardinal.power_natCast]
          _ ≤ max (Cardinal.mk M) Cardinal.aleph0.{u} := by
              induction m with
              | zero =>
                rw [pow_zero]
                exact le_trans (le_of_lt Cardinal.one_lt_aleph0) (le_max_right _ _)
              | succ n ih =>
                rw [pow_succ]
                calc (max (Cardinal.mk M) Cardinal.aleph0.{u}) ^ n *
                      max (Cardinal.mk M) Cardinal.aleph0.{u}
                    ≤ max (Cardinal.mk M) Cardinal.aleph0.{u} *
                        max (Cardinal.mk M) Cardinal.aleph0.{u} :=
                      mul_le_mul' ih le_rfl
                  _ = max (Cardinal.mk M) Cardinal.aleph0.{u} :=
                      Cardinal.mul_eq_self (le_max_right _ _)
          _ < Cardinal.lift.{u} Cardinal.dominatingNumber := max_lt hM_card h_aleph0_lt_d
      exact isMengerSpace_of_mk_lt_dominatingNumber hpow_lt
    · rcases hF with ⟨K, hK_comp, rfl⟩
      have hpre_sigma : IsSigmaCompact (f ⁻¹' ⋃ k : ℕ, K k) := by
        rw [Set.preimage_iUnion]
        exact isSigmaCompact_iUnion_of_isCompact (fun k ↦ f ⁻¹' K k)
          fun k ↦ hf_prop.isCompact_preimage (hK_comp k)
      obtain ⟨t, ht⟩ := exists_subset_eventuallyLeSet_of_isSigmaCompact hpre_sigma
      have hB_sub : B ⊆ eventuallyLeSet t := fun s hs ↦ ht (hMF ⟨s, hs, rfl⟩)
      exact hB_unb (Topology.isEventuallyBoundedSeq_iff.mpr ⟨t, fun s hs ↦ hB_sub hs⟩)
  · -- Case 2: `b = d`
    obtain ⟨Q, hQ_cnt, hQ_dense⟩ := TopologicalSpace.exists_countable_dense X
    obtain ⟨t, _, ht_dom⟩ := exists_scale_of_boundingNumber_eq_dominatingNumber hbd
    let FSeq : Cardinal.dominatingNumber.ord.ToType → Set X := fun α ↦
      f '' eventuallyLeSet (t α)
    have hFSeq_sigma : ∀ α, IsSigmaCompact (FSeq α) := fun α ↦
      (isSigmaCompact_eventuallyLeSet (t α)).image hf_prop.continuous
    obtain ⟨mSeq, GSeq, _, hG_prop, hG_univ⟩ :=
      exists_gdelta_scale_enumeration hno_int hQ_cnt hQ_dense hbd
    obtain ⟨x, _, _, _, _, _, hB_not_F, hconc⟩ :=
      exists_michael_concentrated_set hno_int hQ_cnt hQ_dense hbd
        FSeq hFSeq_sigma mSeq GSeq hG_prop hG_univ
    let M : Set X := Q ∪ Set.range x
    refine ⟨M, fun m ↦ ?_, fun F hF hMF ↦ ?_⟩
    · have h_aleph0_lt_d : Cardinal.aleph0.{0} < Cardinal.dominatingNumber :=
        hbd ▸ Cardinal.aleph0_lt_boundingNumber
      have hPUnit_lt : Cardinal.mk PUnit.{1} < Cardinal.lift.{0} Cardinal.dominatingNumber := by
        simpa only [Cardinal.lift_uzero, Cardinal.mk_punit] using
          Cardinal.one_lt_aleph0.trans h_aleph0_lt_d
      have hprod := isMengerSpace_prod_fin_power_of_concentration hbd hQ_cnt
        hconc m PUnit.{1} hPUnit_lt
      let e : (PUnit.{1} × (Fin m → M)) ≃ₜ (Fin m → M) := Homeomorph.punitProd (Fin m → M)
      exact Homeomorph.isMengerSpace e hprod
    · obtain ⟨α, hF_sub⟩ :=
        exists_idx_subset_image_eventuallyLeSet_of_isSigmaCompact hf_prop hf_surj ht_dom hF
      exact hB_not_F α (Subset.trans Set.subset_union_right (Subset.trans hMF hF_sub))

/-- Corollary: the subset $M \subseteq X$ provided by
`exists_subset_all_finite_powers_menger_not_subset_isSigmaCompact` is not $\sigma$-compact. -/
theorem exists_subset_all_finite_powers_menger_not_isSigmaCompact
    {X : Type u} [TopologicalSpace X] [TopologicalSpace.IsCompletelyMetrizableSpace X]
    [TopologicalSpace.SeparableSpace X] [Nonempty X]
    (hno_int : ∀ K : Set X, IsCompact K → interior K = ∅) :
    ∃ M : Set X,
      (∀ m : ℕ, Topology.IsMengerSpace (Fin m → M)) ∧
      ¬ IsSigmaCompact M := by
  obtain ⟨M, hM_menger, hM_not_sub⟩ :=
    exists_subset_all_finite_powers_menger_not_subset_isSigmaCompact hno_int
  exact ⟨M, hM_menger, fun hM_sig ↦ hM_not_sub M hM_sig Subset.rfl⟩

/-- Non-vacuity witness on Baire space $\mathbb{N}^{\mathbb{N}}$: there exists a subset
$M \subseteq \mathbb{N}^{\mathbb{N}}$ all of whose finite powers have the Menger property, while
$M$ is not contained in any $\sigma$-compact subset of $\mathbb{N}^{\mathbb{N}}$. -/
theorem exists_subset_all_finite_powers_menger_not_subset_isSigmaCompact_baire :
    ∃ M : Set (ℕ → ℕ),
      (∀ m : ℕ, Topology.IsMengerSpace (Fin m → M)) ∧
      ∀ F : Set (ℕ → ℕ), IsSigmaCompact F → ¬ M ⊆ F := by
  refine exists_subset_all_finite_powers_menger_not_subset_isSigmaCompact fun K hK ↦ ?_
  obtain ⟨b, hb⟩ := Descriptive.exists_le_of_isCompact_baire hK
  ext f
  simp only [mem_empty_iff_false, iff_false]
  intro hf
  obtain ⟨U, hU_sub, hU_open, hfU⟩ := mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hf)
  rw [isOpen_pi_iff] at hU_open
  obtain ⟨I, u, hfI, hI_sub⟩ := hU_open f hfU
  let m : ℕ := I.sup id + 1
  let g : ℕ → ℕ := fun n ↦ if n ∈ I then f n else b m + 1
  have hg_mem : g ∈ U := by
    refine hI_sub fun i hi ↦ ?_
    have hiI : i ∈ I := Finset.mem_coe.mp hi
    have hgi : g i = f i := by simp [g, hiI]
    rw [hgi]
    exact (hfI i hiI).2
  have hle : g m ≤ b m := hb g (hU_sub hg_mem) m
  have hm_not_I : m ∉ I := fun hmI ↦
    Nat.not_lt_of_ge (Finset.le_sup (f := id) hmI) (Nat.lt_succ_self (I.sup id))
  have hgm : g m = b m + 1 := by simp [g, hm_not_I]
  omega

end MainTheorem

end Papers.arxiv_2305_10797
