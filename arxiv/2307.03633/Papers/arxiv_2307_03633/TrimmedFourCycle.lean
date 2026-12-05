module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trung Chau, Selvi Kara, Augustine O'Keefe,
   "The MorseResolutions package for Macaulay2", arXiv:2307.03633v1,
   https://arxiv.org/abs/2307.03633v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_03633.CycleBridgeDefs
public import PaperLib.RingTheory.GradedResolution.MonomialResolution.Minimality

/-!
# Universal Minimality of Trimmed Lyubeznik Resolutions for the 4-Cycle Edge Ideal

This module formalizes the concluding theorem of Subsection 4.2 (`main.tex:475`) of
Chau–Kara–O'Keefe (`arXiv:2307.03633`): for the edge ideal `I = (cycleGraph 4).edgeIdeal k`
and **any** pair of total orders `(ord₁, ord₂)` on its minimal monomial generators, the trimmed
Lyubeznik graded resolution of `R/I` is minimal with Morse ranks `[1, 4, 4, 1, 0]`.

Rather than enumerating all `24 × 24 = 576` pairs of total orders, we give a uniform conceptual
proof parameterized by any bijection `e : Fin 4 ≃ V` (covering both `V = Fin 4` and universe
lifts `V = ULift.{u} (Fin 4)`):

1. Letting `m₀ : Fin 4` be the `ord₁`-minimum generator, a Taylor cell `S` is Lyubeznik-critical
   iff `¬ (m₀ + 1 ∈ S ∧ m₀ + 3 ∈ S)` (`isCriticalCell_lyubeznik_c4Map_iff`).
2. The only Lyubeznik-critical cells with nonempty bridges are `{m₀, m₀ + 1, m₀ + 2}` (unique
   bridge `m₀ + 1`) and `{m₀, m₀ + 2, m₀ + 3}` (unique bridge `m₀ + 3`), both erasing to
   `{m₀, m₀ + 2}`, so `trimmedLyubeznikSubmatching` matches whichever has the `ord₂`-smaller
   bridge with `{m₀, m₀ + 2}` and leaves the other 3-cell critical
   (`trimmedLyubeznikSubmatching_c4Map_eq`).
3. Every remaining critical cell has a distinct vertex-cover cardinality (`0, 2, 3, 4` at
   homological degrees `0, 1, 2, 3`), hence distinct `cellLcm` across adjacent homological degrees,
   yielding minimality for every `(ord₁, ord₂)`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2307_03633

universe u

open MvPolynomial SimpleGraph

/-! ### 1. Renamed 4-Cycle Edge Ideal and Combinatorial Bridge Setup -/

section RenamedC4

/-- Edge ideal of `cycleGraph 4` transferred along a vertex bijection `e : Fin 4 ≃ V`. -/
noncomputable def c4RenameIdeal (k : Type*) [CommRing k] {V : Type*} (e : Fin 4 ≃ V) :
    Ideal (MvPolynomial V k) :=
  Ideal.map (MvPolynomial.rename e).toRingHom ((cycleGraph 4).edgeIdeal k)

/-- Definitional unfolding of `c4RenameIdeal`. -/
lemma c4RenameIdeal_def (k : Type*) [CommRing k] {V : Type*} (e : Fin 4 ≃ V) :
    c4RenameIdeal k e =
      Ideal.map (MvPolynomial.rename e).toRingHom ((cycleGraph 4).edgeIdeal k) := by
  rw [c4RenameIdeal]

/-- Exponent vector of the `i`-th cycle edge of `cycleGraph 4` transferred along `e`. -/
noncomputable def c4EdgeExp {V : Type*} (e : Fin 4 ≃ V) (i : Fin 4) : V →₀ ℕ :=
  Finsupp.equivMapDomain e (cycleEdgeExp 4 i)

/-- Definitional unfolding of `c4EdgeExp`. -/
lemma c4EdgeExp_def {V : Type*} (e : Fin 4 ≃ V) (i : Fin 4) :
    c4EdgeExp e i = Finsupp.equivMapDomain e (cycleEdgeExp 4 i) := by
  rw [c4EdgeExp]

/-- Evaluation of `c4EdgeExp e i` at `e v`. -/
@[simp] theorem c4EdgeExp_apply_coe {V : Type*} (e : Fin 4 ≃ V) (i v : Fin 4) :
    c4EdgeExp e i (e v) = if v = i ∨ v = i + 1 then 1 else 0 := by
  rw [c4EdgeExp_def, Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply,
    cycleEdgeExp_apply (by decide : 2 ≤ 4)]

/-- Injectivity of `c4EdgeExp e`. -/
theorem c4EdgeExp_injective {V : Type*} (e : Fin 4 ≃ V) : Function.Injective (c4EdgeExp e) :=
  fun _ _ hij ↦ cycleEdgeExp_injective (Nat.le_succ 3) <| Finsupp.ext fun v ↦ by
    have hv := congrArg (fun f : V →₀ ℕ ↦ f (e v)) hij
    simpa only [c4EdgeExp_def, Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply] using hv

/-- Coordinatewise antichain property of `c4EdgeExp e`. -/
theorem c4EdgeExp_pairwise_not_le {V : Type*} (e : Fin 4 ≃ V) :
    Pairwise fun i j ↦ ¬ c4EdgeExp e i ≤ c4EdgeExp e j := fun _ _ hij hle ↦
  cycleEdgeExp_pairwise_not_le (Nat.le_succ 3) hij fun v ↦ by
    have hv := hle (e v)
    simpa only [c4EdgeExp_def, Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply] using hv

/-- Monomial generating set for `c4RenameIdeal k e`. -/
theorem c4RenameIdeal_eq_span (k : Type*) [CommRing k] {V : Type*} (e : Fin 4 ≃ V) :
    c4RenameIdeal k e =
      Ideal.span (Set.range fun i : Fin 4 ↦ monomial (c4EdgeExp e i) (1 : k)) := by
  rw [c4RenameIdeal_def, edgeIdeal_cycleGraph_eq_span k (Nat.le_succ 3), Ideal.map_span]
  congr 1; ext p; simp only [Set.mem_image, Set.mem_range]; constructor
  · rintro ⟨q, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, by simp [c4EdgeExp_def, MvPolynomial.rename_monomial,
      Finsupp.equivMapDomain_eq_mapDomain]⟩
  · rintro ⟨i, rfl⟩
    exact ⟨_, ⟨i, rfl⟩, by simp [c4EdgeExp_def, MvPolynomial.rename_monomial,
      Finsupp.equivMapDomain_eq_mapDomain]⟩

/-- `c4RenameIdeal k e` is a monomial ideal. -/
theorem isMonomialIdeal_c4RenameIdeal (k : Type*) [CommRing k] {V : Type*} (e : Fin 4 ≃ V) :
    IsMonomialIdeal (c4RenameIdeal k e) := by
  rw [c4RenameIdeal_eq_span, ← Set.image_univ,
    ← Set.image_image (g := fun α ↦ monomial α (1 : k)) (c4EdgeExp e)]
  exact isMonomialIdeal_span_monomial_image _

/-- Canonical bijection `Fin 4 ≃ minimalMonomialGenFinset (c4RenameIdeal k e)`. -/
noncomputable def c4MapGenEquiv (k : Type*) [CommRing k] [Nontrivial k] {V : Type*} [Finite V]
    (e : Fin 4 ≃ V) : Fin 4 ≃ minimalMonomialGenFinset (c4RenameIdeal k e) :=
  minimalMonomialGenEquivOfAntichain (c4EdgeExp_injective e) (c4EdgeExp_pairwise_not_le e)
    (c4RenameIdeal_eq_span k e)

/-- Definitional unfolding of `c4MapGenEquiv`. -/
lemma c4MapGenEquiv_def (k : Type*) [CommRing k] [Nontrivial k] {V : Type*} [Finite V]
    (e : Fin 4 ≃ V) :
    c4MapGenEquiv k e = minimalMonomialGenEquivOfAntichain (c4EdgeExp_injective e)
      (c4EdgeExp_pairwise_not_le e) (c4RenameIdeal_eq_span k e) := by
  rw [c4MapGenEquiv]

/-- Exponent tuple of `c4MapGenEquiv k e i`. -/
@[simp] theorem genExp_c4MapGenEquiv (k : Type*) [CommRing k] [Nontrivial k] {V : Type*}
    [Finite V] (e : Fin 4 ≃ V) (i : Fin 4) : genExp (c4MapGenEquiv k e i) = c4EdgeExp e i := by
  rw [c4MapGenEquiv_def, genExp_minimalMonomialGenEquivOfAntichain]

/-- Taylor cell of `c4RenameIdeal k e` indexed by `S : Finset (Fin 4)`. -/
noncomputable def c4MapCell (k : Type*) [CommRing k] [Nontrivial k] {V : Type*} [Finite V]
    (e : Fin 4 ≃ V) (S : Finset (Fin 4)) : TaylorCell (c4RenameIdeal k e) :=
  S.map (c4MapGenEquiv k e).toEmbedding

/-- Definitional unfolding of `c4MapCell`. -/
lemma c4MapCell_def (k : Type*) [CommRing k] [Nontrivial k] {V : Type*} [Finite V]
    (e : Fin 4 ≃ V) (S : Finset (Fin 4)) :
    c4MapCell k e S = S.map (c4MapGenEquiv k e).toEmbedding := by
  rw [c4MapCell]

private lemma c4MapCell_injective (k : Type*) [CommRing k] [Nontrivial k] {V : Type*} [Finite V]
    (e : Fin 4 ≃ V) : Function.Injective (c4MapCell k e) := fun _ _ h ↦ by
  rw [c4MapCell_def, c4MapCell_def] at h
  exact Finset.map_injective (c4MapGenEquiv k e).toEmbedding h

private lemma c4MapCell_surjective (k : Type*) [CommRing k] [Nontrivial k] {V : Type*} [Finite V]
    (e : Fin 4 ≃ V) (σ : TaylorCell (c4RenameIdeal k e)) :
    ∃ S : Finset (Fin 4), σ = c4MapCell k e S := by
  refine ⟨σ.map (c4MapGenEquiv k e).symm.toEmbedding, ?_⟩
  rw [c4MapCell_def, Finset.map_map]; ext m; simp

private lemma c4MapCell_card (k : Type*) [CommRing k] [Nontrivial k] {V : Type*} [Finite V]
    (e : Fin 4 ≃ V) (S : Finset (Fin 4)) : (c4MapCell k e S).card = S.card := by
  rw [c4MapCell_def, Finset.card_map]

private lemma c4MapCell_erase (k : Type*) [CommRing k] [Nontrivial k] {V : Type*} [Finite V]
    (e : Fin 4 ≃ V) [DecidableEq (minimalMonomialGenFinset (c4RenameIdeal k e))]
    (S : Finset (Fin 4)) (b : Fin 4) :
    (c4MapCell k e S).erase (c4MapGenEquiv k e b) = c4MapCell k e (S.erase b) := by
  ext m; simp only [Finset.mem_erase, c4MapCell_def, Finset.mem_map, Equiv.coe_toEmbedding]
  exact ⟨fun ⟨hne, j, hj, hm⟩ ↦ ⟨j, ⟨fun h ↦ hne (hm ▸ congrArg _ h), hj⟩, hm⟩,
    fun ⟨j, ⟨hne, hj⟩, hm⟩ ↦ ⟨fun h ↦ hne ((c4MapGenEquiv k e).injective (hm.trans h)),
      j, hj, hm⟩⟩

private def c4Cover (S : Finset (Fin 4)) : Finset (Fin 4) :=
  Finset.univ.filter fun v : Fin 4 ↦ v ∈ S ∨ v - 1 ∈ S

private def c4Br (S : Finset (Fin 4)) : Finset (Fin 4) :=
  S.filter fun i : Fin 4 ↦ i - 1 ∈ S ∧ i + 1 ∈ S

private lemma c4Cover_eq_cycleCover (S : Finset (Fin 4)) : c4Cover S = cycleCover 4 S := by
  ext v; simp [c4Cover, mem_cycleCover_iff]

private lemma c4Br_eq_cycleBridges (S : Finset (Fin 4)) : c4Br S = cycleBridges 4 S := by
  ext i; simp [c4Br]

private lemma c4Map_cellLcmExp_apply (k : Type*) [CommRing k] [Nontrivial k] {V : Type*} [Finite V]
    (e : Fin 4 ≃ V) (S : Finset (Fin 4)) (v : Fin 4) :
    cellLcmExp (c4MapCell k e S) (e v) = if v ∈ cycleCover 4 S then 1 else 0 := by
  classical
  let α : V →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm fun w ↦ if e.symm w ∈ cycleCover 4 S then 1 else 0
  have hα_apply : ∀ w : V, α w = if e.symm w ∈ cycleCover 4 S then 1 else 0 := fun w ↦ rfl
  have hle : cellLcmExp (c4MapCell k e S) ≤ α := by
    rw [cellLcmExp_def, c4MapCell_def, Finset.sup_le_iff]
    intro m hm; obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hm; intro w
    obtain ⟨u, rfl⟩ := e.surjective w
    change (genExp (c4MapGenEquiv k e i)) (e u) ≤ α (e u)
    rw [genExp_c4MapGenEquiv, c4EdgeExp_apply_coe, hα_apply, Equiv.symm_apply_apply]
    split_ifs with hu1 hu2
    · exact le_rfl
    · exfalso; apply hu2; rw [mem_cycleCover_iff]
      rcases hu1 with rfl | rfl
      · exact Or.inl hi
      · exact Or.inr (by simpa only [add_sub_cancel_right] using hi)
    · exact Nat.zero_le _
    · exact le_rfl
  have hge : α ≤ cellLcmExp (c4MapCell k e S) := by
    intro w; obtain ⟨u, rfl⟩ := e.surjective w
    rw [hα_apply, Equiv.symm_apply_apply]
    split_ifs with hu
    · rw [mem_cycleCover_iff] at hu
      rcases hu with hu | hu
      · have hmem : c4MapGenEquiv k e u ∈ c4MapCell k e S := by
          rw [c4MapCell_def]; exact Finset.mem_map.mpr ⟨u, hu, rfl⟩
        have hsup := Finset.le_sup (f := genExp) hmem (e u)
        rw [← cellLcmExp_def] at hsup
        change genExp (c4MapGenEquiv k e u) (e u) ≤ _ at hsup
        rw [genExp_c4MapGenEquiv, c4EdgeExp_apply_coe,
          ite_eq_left_iff.mpr fun h ↦ False.elim (h (Or.inl rfl))] at hsup
        exact hsup
      · have hmem : c4MapGenEquiv k e (u - 1) ∈ c4MapCell k e S := by
          rw [c4MapCell_def]; exact Finset.mem_map.mpr ⟨u - 1, hu, rfl⟩
        have hsup := Finset.le_sup (f := genExp) hmem (e u)
        rw [← cellLcmExp_def] at hsup
        change genExp (c4MapGenEquiv k e (u - 1)) (e u) ≤ _ at hsup
        rw [genExp_c4MapGenEquiv, c4EdgeExp_apply_coe,
          ite_eq_left_iff.mpr fun h ↦ False.elim (h (Or.inr (sub_add_cancel u 1).symm))] at hsup
        exact hsup
    · exact Nat.zero_le _
  exact (le_antisymm (hle (e v)) (hge (e v))).trans
    (by rw [hα_apply, Equiv.symm_apply_apply])

/-- Two cells of `c4RenameIdeal k e` have equal `cellLcm` iff their vertex covers agree. -/
theorem c4Map_cellLcm_eq_iff (k : Type*) [CommRing k] [Nontrivial k] {V : Type*} [Finite V]
    (e : Fin 4 ≃ V) (S T : Finset (Fin 4)) :
    cellLcm (c4MapCell k e S) = cellLcm (c4MapCell k e T) ↔ cycleCover 4 S = cycleCover 4 T := by
  rw [cellLcm_eq_cellLcm_iff]; constructor
  · intro h; ext v
    have hv := congrArg (fun f : V →₀ ℕ ↦ f (e v)) h
    rw [c4Map_cellLcmExp_apply, c4Map_cellLcmExp_apply] at hv
    by_cases hS : v ∈ cycleCover 4 S <;> by_cases hT : v ∈ cycleCover 4 T <;> simp [hS, hT] at hv ⊢
  · intro h; ext w; obtain ⟨v, rfl⟩ := e.surjective w
    rw [c4Map_cellLcmExp_apply, c4Map_cellLcmExp_apply, h]

private lemma c4Map_dvd_cellLcm_iff (k : Type*) [CommRing k] [Nontrivial k] {V : Type*} [Finite V]
    (e : Fin 4 ≃ V) (T : Finset (Fin 4)) (m : Fin 4) :
    (c4MapGenEquiv k e m : MvPolynomial V k) ∣ cellLcm (c4MapCell k e T) ↔
      m ∈ T ∨ (m - 1 ∈ T ∧ m + 1 ∈ T) := by
  rw [coe_dvd_cellLcm_iff, genExp_c4MapGenEquiv]
  have hle : c4EdgeExp e m ≤ cellLcmExp (c4MapCell k e T) ↔
      m ∈ cycleCover 4 T ∧ m + 1 ∈ cycleCover 4 T := by
    constructor
    · intro h; have h0 := h (e m); have h1 := h (e (m + 1))
      rw [c4EdgeExp_apply_coe, ite_eq_left_iff.mpr fun h' ↦ False.elim (h' (Or.inl rfl)),
        c4Map_cellLcmExp_apply] at h0
      rw [c4EdgeExp_apply_coe, ite_eq_left_iff.mpr fun h' ↦ False.elim (h' (Or.inr rfl)),
        c4Map_cellLcmExp_apply] at h1
      split_ifs at h0 with ha <;> split_ifs at h1 with hb <;> first | exact ⟨ha, hb⟩ | omega
    · rintro ⟨ha, hb⟩ w; obtain ⟨v, rfl⟩ := e.surjective w
      rw [c4EdgeExp_apply_coe, c4Map_cellLcmExp_apply]
      split_ifs with hv hc
      · exact le_rfl
      · rcases hv with rfl | rfl <;> exact False.elim (hc (by assumption))
      · exact Nat.zero_le _
      · exact le_rfl
  rw [hle, mem_cycleCover_iff, mem_cycleCover_iff, add_sub_cancel_right]
  tauto

private lemma c4Map_cellBridges (k : Type*) [CommRing k] [Nontrivial k] {V : Type*} [Finite V]
    (e : Fin 4 ≃ V) (S : Finset (Fin 4)) :
    cellBridges (c4RenameIdeal k e) (c4MapCell k e S) =
      (c4Br S).map (c4MapGenEquiv k e).toEmbedding := by
  classical
  ext g; simp only [Finset.mem_map, Equiv.coe_toEmbedding]; constructor
  · intro hg
    have hgS : g ∈ c4MapCell k e S := cellBridges_subset _ _ hg
    rw [c4MapCell_def, Finset.mem_map] at hgS; obtain ⟨i, hi, rfl⟩ := hgS
    simp only [Equiv.coe_toEmbedding] at hg
    rw [mem_cellBridges_iff, isCellBridge_iff_dvd, c4MapCell_erase, c4Map_dvd_cellLcm_iff] at hg
    have hbr : i - 1 ∈ S ∧ i + 1 ∈ S := by
      rcases hg.2 with h1 | h2
      · exact absurd rfl (Finset.mem_erase.mp h1).1
      · exact ⟨(Finset.mem_erase.mp h2.1).2, (Finset.mem_erase.mp h2.2).2⟩
    exact ⟨i, by simp [c4Br, hi, hbr], rfl⟩
  · rintro ⟨i, hi, rfl⟩
    simp only [c4Br, Finset.mem_filter] at hi
    rw [mem_cellBridges_iff, isCellBridge_iff_dvd, c4MapCell_erase, c4Map_dvd_cellLcm_iff]
    refine ⟨by rw [c4MapCell_def]; exact Finset.mem_map.mpr ⟨i, hi.1, rfl⟩, Or.inr ⟨?_, ?_⟩⟩
    · exact Finset.mem_erase.mpr ⟨fin_sub_one_ne_self (by decide) i, hi.2.1⟩
    · exact Finset.mem_erase.mpr ⟨fin_add_one_ne_self (by decide) i, hi.2.2⟩

private lemma c4Map_smallestBridge (k : Type*) [CommRing k] [Nontrivial k] {V : Type*} [Finite V]
    (e : Fin 4 ≃ V) (ord : LinearOrder (minimalMonomialGenFinset (c4RenameIdeal k e)))
    {S : Finset (Fin 4)} (h : (cycleBridges 4 S).Nonempty)
    (h' : (cellBridges (c4RenameIdeal k e) (c4MapCell k e S)).Nonempty) :
    let ord0 := @linearOrderOfEquiv _ _ ord (c4MapGenEquiv k e).symm
    smallestBridge ord (c4MapCell k e S) h' =
      c4MapGenEquiv k e (cycleSmallestBridge 4 ord0 S h) := by
  let ord0 := @linearOrderOfEquiv _ _ ord (c4MapGenEquiv k e).symm; let _ := ord0
  rw [smallestBridge_eq_iff, c4Map_cellBridges, c4Br_eq_cycleBridges]
  refine ⟨Finset.mem_map.mpr ⟨_, cycleSmallestBridge_mem_cycleBridges 4 ord0 h, rfl⟩,
    fun u hu ↦ ?_⟩
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hu
  exact (@linearOrderOfEquiv_le_iff _ _ ord (c4MapGenEquiv k e).symm _ _).mp
    (cycleSmallestBridge_le 4 ord0 h hj)

end RenamedC4

/-! ### 2. Universal Trimmed Lyubeznik Minimality for Any `(ord₁, ord₂)` -/

section UniversalTrimmedC4

private def c4Set4 (b0 b1 b2 b3 : Bool) : Finset (Fin 4) :=
  (if b0 then {0} else ∅) ∪ (if b1 then {1} else ∅) ∪
    (if b2 then {2} else ∅) ∪ (if b3 then {3} else ∅)

private lemma mem_c4Set4 (b0 b1 b2 b3 : Bool) (i : Fin 4) :
    i ∈ c4Set4 b0 b1 b2 b3 ↔
      (match i with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3) = true := by
  fin_cases i <;> cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

private lemma forall_c4Fin4 {P : Finset (Fin 4) → Prop} (S : Finset (Fin 4))
    (h : ∀ b0 b1 b2 b3 : Bool, P (c4Set4 b0 b1 b2 b3)) : P S := by
  have hEq :
      S = c4Set4 (decide (0 ∈ S)) (decide (1 ∈ S)) (decide (2 ∈ S)) (decide (3 ∈ S)) := by
    ext i; fin_cases i <;> simp [mem_c4Set4]
  rw [hEq]; exact h _ _ _ _

private lemma fin4_opp_cases (m₀ j : Fin 4) :
    (j - 1 = m₀ ∧ j + 1 = m₀ + 2) ∨ (j - 1 = m₀ + 2 ∧ j + 1 = m₀) ∨
      (j - 1 = m₀ + 1 ∧ j + 1 = m₀ + 3) ∨ (j - 1 = m₀ + 3 ∧ j + 1 = m₀ + 1) := by
  revert m₀ j; decide

private lemma fin4_opp_ne (m₀ : Fin 4) : m₀ + 1 ≠ m₀ ∧ m₀ + 3 ≠ m₀ ∧ m₀ + 1 ≠ m₀ + 3 := by
  revert m₀; decide

private lemma fin4_c4Br_of_ge3 (S : Finset (Fin 4)) (m₀ : Fin 4) :
    (c4Br S).Nonempty → ¬ (m₀ + 1 ∈ S ∧ m₀ + 3 ∈ S) →
      (S = {m₀, m₀ + 1, m₀ + 2} ∨ S = {m₀, m₀ + 2, m₀ + 3}) := by
  refine forall_c4Fin4 S (P := fun U ↦ (c4Br U).Nonempty → ¬ (m₀ + 1 ∈ U ∧ m₀ + 3 ∈ U) →
    (U = {m₀, m₀ + 1, m₀ + 2} ∨ U = {m₀, m₀ + 2, m₀ + 3})) fun b0 b1 b2 b3 ↦ ?_
  revert b0 b1 b2 b3 m₀; decide

private lemma fin4_c4Br_T1 (m₀ : Fin 4) :
    c4Br {m₀, m₀ + 1, m₀ + 2} = {m₀ + 1} ∧
      ({m₀, m₀ + 1, m₀ + 2} : Finset (Fin 4)).erase (m₀ + 1) = {m₀, m₀ + 2} ∧
      ¬ (m₀ + 1 ∈ ({m₀, m₀ + 1, m₀ + 2} : Finset (Fin 4)) ∧
        m₀ + 3 ∈ ({m₀, m₀ + 1, m₀ + 2} : Finset (Fin 4))) := by
  revert m₀; decide

private lemma fin4_c4Br_T2 (m₀ : Fin 4) :
    c4Br {m₀, m₀ + 2, m₀ + 3} = {m₀ + 3} ∧
      ({m₀, m₀ + 2, m₀ + 3} : Finset (Fin 4)).erase (m₀ + 3) = {m₀, m₀ + 2} ∧
      ¬ (m₀ + 1 ∈ ({m₀, m₀ + 2, m₀ + 3} : Finset (Fin 4)) ∧
        m₀ + 3 ∈ ({m₀, m₀ + 2, m₀ + 3} : Finset (Fin 4))) := by
  revert m₀; decide

private lemma fin4_opp_not_mem (m₀ : Fin 4) :
    ¬ (m₀ + 1 ∈ ({m₀, m₀ + 2} : Finset (Fin 4)) ∧
      m₀ + 3 ∈ ({m₀, m₀ + 2} : Finset (Fin 4))) := by
  revert m₀; decide

private lemma fin4_trimmed_crit_win (S : Finset (Fin 4)) (m₀ : Fin 4) :
    let P (U : Finset (Fin 4)) : Prop :=
      ¬ (m₀ + 1 ∈ U ∧ m₀ + 3 ∈ U) ∧ U ≠ {m₀, m₀ + 1, m₀ + 2} ∧ U ≠ {m₀, m₀ + 2}
    ((S.card = 0 ∧ P S) ↔ S ∈ ({∅} : Finset (Finset (Fin 4)))) ∧
    ((S.card = 1 ∧ P S) ↔ S ∈ ({{0}, {1}, {2}, {3}} : Finset (Finset (Fin 4)))) ∧
    ((S.card = 2 ∧ P S) ↔
      S ∈ ({{0, 1}, {1, 2}, {2, 3}, {0, 3}} : Finset (Finset (Fin 4)))) ∧
    ((S.card = 3 ∧ P S) ↔ S ∈ ({{m₀, m₀ + 2, m₀ + 3}} : Finset (Finset (Fin 4)))) ∧
    (4 ≤ S.card → ¬ P S) ∧
    (P S → (c4Cover S).card = if S.card = 0 then 0 else S.card + 1) := by
  refine forall_c4Fin4 S (P := fun U ↦
    let P (Z : Finset (Fin 4)) : Prop :=
      ¬ (m₀ + 1 ∈ Z ∧ m₀ + 3 ∈ Z) ∧ Z ≠ {m₀, m₀ + 1, m₀ + 2} ∧ Z ≠ {m₀, m₀ + 2}
    ((U.card = 0 ∧ P U) ↔ U ∈ ({∅} : Finset (Finset (Fin 4)))) ∧
    ((U.card = 1 ∧ P U) ↔ U ∈ ({{0}, {1}, {2}, {3}} : Finset (Finset (Fin 4)))) ∧
    ((U.card = 2 ∧ P U) ↔
      U ∈ ({{0, 1}, {1, 2}, {2, 3}, {0, 3}} : Finset (Finset (Fin 4)))) ∧
    ((U.card = 3 ∧ P U) ↔ U ∈ ({{m₀, m₀ + 2, m₀ + 3}} : Finset (Finset (Fin 4)))) ∧
    (4 ≤ U.card → ¬ P U) ∧
    (P U → (c4Cover U).card = if U.card = 0 then 0 else U.card + 1)) fun b0 b1 b2 b3 ↦ ?_
  dsimp only; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (revert b0 b1 b2 b3 m₀; decide)

private lemma fin4_trimmed_crit_lose (S : Finset (Fin 4)) (m₀ : Fin 4) :
    let P (U : Finset (Fin 4)) : Prop :=
      ¬ (m₀ + 1 ∈ U ∧ m₀ + 3 ∈ U) ∧ U ≠ {m₀, m₀ + 2, m₀ + 3} ∧ U ≠ {m₀, m₀ + 2}
    ((S.card = 0 ∧ P S) ↔ S ∈ ({∅} : Finset (Finset (Fin 4)))) ∧
    ((S.card = 1 ∧ P S) ↔ S ∈ ({{0}, {1}, {2}, {3}} : Finset (Finset (Fin 4)))) ∧
    ((S.card = 2 ∧ P S) ↔
      S ∈ ({{0, 1}, {1, 2}, {2, 3}, {0, 3}} : Finset (Finset (Fin 4)))) ∧
    ((S.card = 3 ∧ P S) ↔ S ∈ ({{m₀, m₀ + 1, m₀ + 2}} : Finset (Finset (Fin 4)))) ∧
    (4 ≤ S.card → ¬ P S) ∧
    (P S → (c4Cover S).card = if S.card = 0 then 0 else S.card + 1) := by
  refine forall_c4Fin4 S (P := fun U ↦
    let P (Z : Finset (Fin 4)) : Prop :=
      ¬ (m₀ + 1 ∈ Z ∧ m₀ + 3 ∈ Z) ∧ Z ≠ {m₀, m₀ + 2, m₀ + 3} ∧ Z ≠ {m₀, m₀ + 2}
    ((U.card = 0 ∧ P U) ↔ U ∈ ({∅} : Finset (Finset (Fin 4)))) ∧
    ((U.card = 1 ∧ P U) ↔ U ∈ ({{0}, {1}, {2}, {3}} : Finset (Finset (Fin 4)))) ∧
    ((U.card = 2 ∧ P U) ↔
      U ∈ ({{0, 1}, {1, 2}, {2, 3}, {0, 3}} : Finset (Finset (Fin 4)))) ∧
    ((U.card = 3 ∧ P U) ↔ U ∈ ({{m₀, m₀ + 1, m₀ + 2}} : Finset (Finset (Fin 4)))) ∧
    (4 ≤ U.card → ¬ P U) ∧
    (P U → (c4Cover U).card = if U.card = 0 then 0 else U.card + 1)) fun b0 b1 b2 b3 ↦ ?_
  dsimp only; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (revert b0 b1 b2 b3 m₀; decide)

/-- Conceptual characterization of Lyubeznik-critical cells for `c4RenameIdeal k e` under **any**
linear order `ord₁`: letting `m₀` be the `ord₁`-minimum generator, `S` is critical iff it does
not contain `{m₀ + 1, m₀ + 3}`. -/
theorem isCriticalCell_lyubeznik_c4Map_iff (k : Type*) [CommRing k] [Nontrivial k] {V : Type*}
    [Finite V] (e : Fin 4 ≃ V) (ord₁ : LinearOrder (minimalMonomialGenFinset (c4RenameIdeal k e)))
    (S : Finset (Fin 4)) :
    let ord0₁ := @linearOrderOfEquiv _ _ ord₁ (c4MapGenEquiv k e).symm
    let m₀ := @Finset.min' (Fin 4) ord0₁ Finset.univ Finset.univ_nonempty
    IsCriticalCell (lyubeznikMatching (c4RenameIdeal k e) ord₁) (c4MapCell k e S) ↔
      ¬ (m₀ + 1 ∈ S ∧ m₀ + 3 ∈ S) := by
  let ord0₁ := @linearOrderOfEquiv _ _ ord₁ (c4MapGenEquiv k e).symm
  let m₀ := @Finset.min' (Fin 4) ord0₁ Finset.univ Finset.univ_nonempty
  let _ := ord₁
  have hm₀_min : ∀ j : Fin 4, c4MapGenEquiv k e m₀ ≤ c4MapGenEquiv k e j := fun j ↦
    (@linearOrderOfEquiv_le_iff _ _ ord₁ (c4MapGenEquiv k e).symm _ _).mpr
      (@Finset.min'_le _ ord0₁ Finset.univ j (Finset.mem_univ j))
  rw [isCriticalCell_lyubeznikMatching_iff_forall_subset ord₁ (c4MapCell k e S)]
  constructor
  · rintro h ⟨h1, h3⟩
    have hτS : c4MapCell k e {m₀ + 1, m₀ + 3} ⊆ c4MapCell k e S := by
      rw [c4MapCell_def, c4MapCell_def]
      exact Finset.map_subset_map.mpr
        (Finset.insert_subset_iff.mpr ⟨h1, Finset.singleton_subset_iff.mpr h3⟩)
    have hτne : (c4MapCell k e {m₀ + 1, m₀ + 3}).Nonempty := by
      rw [c4MapCell_def]
      exact ⟨c4MapGenEquiv k e (m₀ + 1),
        Finset.mem_map.mpr ⟨m₀ + 1, Finset.mem_insert_self _ _, rfl⟩⟩
    have hm₀_dvd :
        (c4MapGenEquiv k e m₀ : MvPolynomial V k) ∣ cellLcm (c4MapCell k e {m₀ + 1, m₀ + 3}) := by
      rw [c4Map_dvd_cellLcm_iff]
      have hsub1 : ∀ x : Fin 4, x - 1 = x + 3 := by decide
      exact Or.inr ⟨hsub1 m₀ ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
        Finset.mem_insert_self _ _⟩
    have hle := h hτS hτne (c4MapGenEquiv k e m₀) hm₀_dvd
    have hmem' : (c4MapCell k e {m₀ + 1, m₀ + 3}).min' hτne ∈
        ({m₀ + 1, m₀ + 3} : Finset (Fin 4)).map (c4MapGenEquiv k e).toEmbedding := by
      rw [← c4MapCell_def]; exact (c4MapCell k e {m₀ + 1, m₀ + 3}).min'_mem hτne
    simp only [Finset.mem_map, Equiv.coe_toEmbedding] at hmem'
    obtain ⟨j, hj, hje⟩ := hmem'
    have hle' : c4MapGenEquiv k e j ≤ c4MapGenEquiv k e m₀ := hje ▸ hle
    have hle0 : @LE.le _ ord0₁.toLE j m₀ :=
      (@linearOrderOfEquiv_le_iff _ _ ord₁ (c4MapGenEquiv k e).symm _ _).mp hle'
    have hge0 : @LE.le _ ord0₁.toLE m₀ j :=
      @Finset.min'_le _ ord0₁ Finset.univ j (Finset.mem_univ j)
    have heq : j = m₀ := @le_antisymm _ ord0₁.toPartialOrder j m₀ hle0 hge0
    rcases Finset.mem_insert.mp hj with rfl | hj2
    · exact (fin4_opp_ne m₀).1 heq
    · exact (fin4_opp_ne m₀).2.1 ((Finset.mem_singleton.mp hj2) ▸ heq)
  · intro hnot τ hτS hτne m hm
    obtain ⟨j, rfl⟩ := (c4MapGenEquiv k e).surjective m
    let T := τ.map (c4MapGenEquiv k e).symm.toEmbedding
    have hTeq : c4MapCell k e T = τ := by rw [c4MapCell_def, Finset.map_map]; ext u; simp
    have hTS : T ⊆ S := fun z hz ↦ by
      rw [Finset.mem_map] at hz; obtain ⟨u, hu, rfl⟩ := hz
      have huS := hτS hu; rw [c4MapCell_def, Finset.mem_map] at huS
      obtain ⟨w, hw, hwe⟩ := huS
      simp only [Equiv.coe_toEmbedding] at hwe
      exact ((c4MapGenEquiv k e).eq_symm_apply.mpr hwe).symm ▸ hw
    have hdvd : j ∈ T ∨ (j - 1 ∈ T ∧ j + 1 ∈ T) :=
      (c4Map_dvd_cellLcm_iff k e T j).mp (hTeq ▸ hm)
    rcases hdvd with hjT | ⟨hjm, hjp⟩
    · exact τ.min'_le (c4MapGenEquiv k e j) (hTeq ▸ Finset.mem_map.mpr ⟨j, hjT, rfl⟩)
    · have hm₀T : m₀ ∈ T := by
        rcases fin4_opp_cases m₀ j with ⟨ha, _⟩ | ⟨_, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact ha ▸ hjm
        · exact hb ▸ hjp
        · exact absurd ⟨hTS (ha ▸ hjm), hTS (hb ▸ hjp)⟩ hnot
        · exact absurd ⟨hTS (hb ▸ hjp), hTS (ha ▸ hjm)⟩ hnot
      exact (τ.min'_le (c4MapGenEquiv k e m₀)
        (hTeq ▸ Finset.mem_map.mpr ⟨m₀, hm₀T, rfl⟩)).trans (hm₀_min j)

/-- Exact formula for `trimmedLyubeznikSubmatching (c4RenameIdeal k e) ord₁ ord₂` for **any**
pair of linear orders `(ord₁, ord₂)`. -/
theorem trimmedLyubeznikSubmatching_c4Map_eq (k : Type*) [CommRing k] [Nontrivial k] {V : Type*}
    [Finite V] (e : Fin 4 ≃ V)
    (ord₁ ord₂ : LinearOrder (minimalMonomialGenFinset (c4RenameIdeal k e))) :
    let ord0₁ := @linearOrderOfEquiv _ _ ord₁ (c4MapGenEquiv k e).symm
    let ord0₂ := @linearOrderOfEquiv _ _ ord₂ (c4MapGenEquiv k e).symm
    let m₀ := @Finset.min' (Fin 4) ord0₁ Finset.univ Finset.univ_nonempty
    let T_win : Finset (Fin 4) :=
      if @LT.lt _ ord0₂.toLT (m₀ + 1) (m₀ + 3)
      then {m₀, m₀ + 1, m₀ + 2} else {m₀, m₀ + 2, m₀ + 3}
    trimmedLyubeznikSubmatching (c4RenameIdeal k e) ord₁ ord₂ =
      {(c4MapCell k e T_win, c4MapCell k e {m₀, m₀ + 2})} := by
  let I := c4RenameIdeal k e
  let ord0₁ := @linearOrderOfEquiv _ _ ord₁ (c4MapGenEquiv k e).symm
  let ord0₂ := @linearOrderOfEquiv _ _ ord₂ (c4MapGenEquiv k e).symm
  let m₀ := @Finset.min' (Fin 4) ord0₁ Finset.univ Finset.univ_nonempty
  let T₁ : Finset (Fin 4) := {m₀, m₀ + 1, m₀ + 2}
  let T₂ : Finset (Fin 4) := {m₀, m₀ + 2, m₀ + 3}
  let _ := ord₂.toDecidableEq; let _ := ord₂
  let C : Set (TaylorCell I) := {σ | IsCriticalCell (lyubeznikMatching I ord₁) σ}
  have hC : IsDownwardClosedCells C :=
    fun _ _ hσ hτσ ↦ isCriticalCell_lyubeznikMatching_mono hσ hτσ
  have hbr1 : (cellBridges I (c4MapCell k e T₁)).Nonempty := by
    rw [c4Map_cellBridges, (fin4_c4Br_T1 m₀).1]
    exact ⟨_, Finset.mem_map.mpr ⟨_, Finset.mem_singleton_self _, rfl⟩⟩
  have hbr2 : (cellBridges I (c4MapCell k e T₂)).Nonempty := by
    rw [c4Map_cellBridges, (fin4_c4Br_T2 m₀).1]
    exact ⟨_, Finset.mem_map.mpr ⟨_, Finset.mem_singleton_self _, rfl⟩⟩
  have hsb1 : smallestBridge ord₂ (c4MapCell k e T₁) hbr1 = c4MapGenEquiv k e (m₀ + 1) := by
    have hcb : (cycleBridges 4 T₁).Nonempty :=
      ⟨m₀ + 1, by rw [← c4Br_eq_cycleBridges, (fin4_c4Br_T1 m₀).1]; simp⟩
    rw [c4Map_smallestBridge k e ord₂ hcb hbr1]; congr 1
    rw [cycleSmallestBridge_eq_iff, ← c4Br_eq_cycleBridges, (fin4_c4Br_T1 m₀).1]
    exact ⟨Finset.mem_singleton_self _,
      fun i hi ↦ by rw [Finset.mem_singleton.mp hi]; exact @le_rfl _ ord0₂.toPreorder _⟩
  have hsb2 : smallestBridge ord₂ (c4MapCell k e T₂) hbr2 = c4MapGenEquiv k e (m₀ + 3) := by
    have hcb : (cycleBridges 4 T₂).Nonempty :=
      ⟨m₀ + 3, by rw [← c4Br_eq_cycleBridges, (fin4_c4Br_T2 m₀).1]; simp⟩
    rw [c4Map_smallestBridge k e ord₂ hcb hbr2]; congr 1
    rw [cycleSmallestBridge_eq_iff, ← c4Br_eq_cycleBridges, (fin4_c4Br_T2 m₀).1]
    exact ⟨Finset.mem_singleton_self _,
      fun i hi ↦ by rw [Finset.mem_singleton.mp hi]; exact @le_rfl _ ord0₂.toPreorder _⟩
  have hcandC : bmCandidateEdges ord₂ C =
      {(c4MapCell k e T₁, c4MapCell k e {m₀, m₀ + 2}),
       (c4MapCell k e T₂, c4MapCell k e {m₀, m₀ + 2})} := by
    ext ⟨σ, τ⟩; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    rw [mem_bmCandidateEdges_pair_iff_erase]; constructor
    · rintro ⟨hσC, _, hbr, rfl⟩
      obtain ⟨S, rfl⟩ := c4MapCell_surjective k e σ
      have hnot := (isCriticalCell_lyubeznik_c4Map_iff k e ord₁ S).mp hσC
      have hcb : (c4Br S).Nonempty := by
        obtain ⟨m, hm⟩ := hbr; rw [c4Map_cellBridges, Finset.mem_map] at hm
        obtain ⟨i, hi, _⟩ := hm; exact ⟨i, hi⟩
      rcases fin4_c4Br_of_ge3 S m₀ hcb hnot with rfl | rfl
      · have hsb : smallestBridge ord₂ (c4MapCell k e T₁) hbr = c4MapGenEquiv k e (m₀ + 1) := hsb1
        exact Or.inl ⟨rfl, by rw [hsb, c4MapCell_erase, (fin4_c4Br_T1 m₀).2.1]⟩
      · have hsb : smallestBridge ord₂ (c4MapCell k e T₂) hbr = c4MapGenEquiv k e (m₀ + 3) := hsb2
        exact Or.inr ⟨rfl, by rw [hsb, c4MapCell_erase, (fin4_c4Br_T2 m₀).2.1]⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · refine ⟨(isCriticalCell_lyubeznik_c4Map_iff k e ord₁ T₁).mpr (fin4_c4Br_T1 m₀).2.2,
          (isCriticalCell_lyubeznik_c4Map_iff k e ord₁ _).mpr (fin4_opp_not_mem m₀), hbr1, ?_⟩
        rw [hsb1, c4MapCell_erase, (fin4_c4Br_T1 m₀).2.1]
      · refine ⟨(isCriticalCell_lyubeznik_c4Map_iff k e ord₁ T₂).mpr (fin4_c4Br_T2 m₀).2.2,
          (isCriticalCell_lyubeznik_c4Map_iff k e ord₁ _).mpr (fin4_opp_not_mem m₀), hbr2, ?_⟩
        rw [hsb2, c4MapCell_erase, (fin4_c4Br_T2 m₀).2.1]
  have hlt_iff : @LT.lt _ ord₂.toLT (smallestBridge ord₂ (c4MapCell k e T₁) hbr1)
      (smallestBridge ord₂ (c4MapCell k e T₂) hbr2) ↔
      @LT.lt _ ord0₂.toLT (m₀ + 1) (m₀ + 3) := by
    rw [hsb1, hsb2]; exact (@linearOrderOfEquiv_lt_iff _ _ ord₂ (c4MapGenEquiv k e).symm _ _).symm
  rw [trimmedLyubeznikSubmatching_def,
    barileMacchiaMatchingOn_eq_bmStep2Edges_of_isDownwardClosedCells ord₂ hC]
  ext ⟨σ, τ⟩; rw [mem_bmStep2Edges_iff, Set.mem_singleton_iff, hcandC]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  split_ifs with hwin
  · have hlt : smallestBridge ord₂ (c4MapCell k e T₁) hbr1 <
        smallestBridge ord₂ (c4MapCell k e T₂) hbr2 := hlt_iff.mpr hwin
    constructor
    · rintro ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hmin⟩
      · exact ⟨rfl, rfl⟩
      · exact absurd (hmin (Or.inl ⟨rfl, rfl⟩) hbr2 hbr1) (not_le_of_gt hlt)
    · rintro ⟨rfl, rfl⟩; refine ⟨Or.inl ⟨rfl, rfl⟩, fun σ' hσ' ha hb ↦ ?_⟩
      rcases hσ' with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact le_rfl; exact le_of_lt hlt]
  · have hlt0 : @LT.lt _ ord0₂.toLT (m₀ + 3) (m₀ + 1) :=
      @lt_of_le_of_ne _ ord0₂.toPartialOrder _ _ ((@not_lt _ ord0₂ _ _).mp hwin)
        (fin4_opp_ne m₀).2.2.symm
    have hlt : smallestBridge ord₂ (c4MapCell k e T₂) hbr2 <
        smallestBridge ord₂ (c4MapCell k e T₁) hbr1 := by
      rw [hsb1, hsb2]
      exact (@linearOrderOfEquiv_lt_iff _ _ ord₂ (c4MapGenEquiv k e).symm _ _).symm.mpr hlt0
    constructor
    · rintro ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hmin⟩
      · exact absurd (hmin (Or.inr ⟨rfl, rfl⟩) hbr1 hbr2) (not_le_of_gt hlt)
      · exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩; refine ⟨Or.inr ⟨rfl, rfl⟩, fun σ' hσ' ha hb ↦ ?_⟩
      rcases hσ' with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact le_of_lt hlt; exact le_rfl]

private lemma isCriticalCell_trimmed_c4Map_iff (k : Type*) [CommRing k] [Nontrivial k] {V : Type*}
    [Finite V] (e : Fin 4 ≃ V)
    (ord₁ ord₂ : LinearOrder (minimalMonomialGenFinset (c4RenameIdeal k e))) (S : Finset (Fin 4)) :
    let ord0₁ := @linearOrderOfEquiv _ _ ord₁ (c4MapGenEquiv k e).symm
    let ord0₂ := @linearOrderOfEquiv _ _ ord₂ (c4MapGenEquiv k e).symm
    let m₀ := @Finset.min' (Fin 4) ord0₁ Finset.univ Finset.univ_nonempty
    let T_win : Finset (Fin 4) :=
      if @LT.lt _ ord0₂.toLT (m₀ + 1) (m₀ + 3)
      then {m₀, m₀ + 1, m₀ + 2} else {m₀, m₀ + 2, m₀ + 3}
    IsCriticalCell (trimmedLyubeznikMatching (c4RenameIdeal k e) ord₁ ord₂) (c4MapCell k e S) ↔
      (¬ (m₀ + 1 ∈ S ∧ m₀ + 3 ∈ S) ∧ S ≠ T_win ∧ S ≠ {m₀, m₀ + 2}) := by
  have hL := isCriticalCell_lyubeznik_c4Map_iff k e ord₁ S
  have hSub := trimmedLyubeznikSubmatching_c4Map_eq k e ord₁ ord₂
  dsimp only at hL hSub ⊢
  rw [isCriticalCell_trimmedLyubeznikMatching_iff, hL, isCriticalCell_iff, hSub]
  simp only [Set.mem_singleton_iff, forall_eq, ne_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, fun h ↦ h2 (congrArg _ h), fun h ↦ h3 (congrArg _ h)⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, fun h ↦ h2 (c4MapCell_injective k e h), fun h ↦ h3 (c4MapCell_injective k e h)⟩

/-- Universal Morse ranks `[1, 4, 4, 1, 0]` of the trimmed Lyubeznik resolution of
`c4RenameIdeal k e` for **any** pair of total orders `(ord₁, ord₂)`. -/
theorem morseRank_trimmedLyubeznik_c4Map (k : Type*) [CommRing k] [Nontrivial k] {V : Type*}
    [Finite V] (e : Fin 4 ≃ V)
    (ord₁ ord₂ : LinearOrder (minimalMonomialGenFinset (c4RenameIdeal k e))) :
    let I := c4RenameIdeal k e; let A := trimmedLyubeznikMatching I ord₁ ord₂
    morseRank I A 0 = 1 ∧ morseRank I A 1 = 4 ∧ morseRank I A 2 = 4 ∧
      morseRank I A 3 = 1 ∧ (∀ i, 4 ≤ i → morseRank I A i = 0) := by
  let I := c4RenameIdeal k e; let A := trimmedLyubeznikMatching I ord₁ ord₂
  let ord0₁ := @linearOrderOfEquiv _ _ ord₁ (c4MapGenEquiv k e).symm
  let ord0₂ := @linearOrderOfEquiv _ _ ord₂ (c4MapGenEquiv k e).symm
  let m₀ := @Finset.min' (Fin 4) ord0₁ Finset.univ Finset.univ_nonempty
  have hrank : ∀ (i : ℕ) (L : Finset (Finset (Fin 4))),
      (∀ S : Finset (Fin 4), (S.card = i ∧ IsCriticalCell A (c4MapCell k e S)) ↔ S ∈ L) →
      morseRank I A i = L.card := fun i L hL ↦ by
    have hcc : criticalCellsOfCard I A i = L.map ⟨c4MapCell k e, c4MapCell_injective k e⟩ := by
      ext σ; rw [mem_criticalCellsOfCard_iff, Finset.mem_map]; constructor
      · rintro ⟨hc, hcr⟩; obtain ⟨S, rfl⟩ := c4MapCell_surjective k e σ
        rw [c4MapCell_card] at hc; exact ⟨S, (hL S).mp ⟨hc, hcr⟩, rfl⟩
      · rintro ⟨S, hS, rfl⟩; obtain ⟨hc, hcr⟩ := (hL S).mpr hS
        exact ⟨(c4MapCell_card k e S).trans hc, hcr⟩
    rw [morseRank_def, hcc, Finset.card_map]
  have hzero : ∀ (P : Finset (Fin 4) → Prop), (∀ S, IsCriticalCell A (c4MapCell k e S) ↔ P S) →
      (∀ S, 4 ≤ S.card → ¬ P S) → ∀ i, 4 ≤ i → morseRank I A i = 0 := fun P hP h4 i hi ↦ by
    have hcc : criticalCellsOfCard I A i = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun σ hσ ↦ by
        obtain ⟨hc, hcr⟩ := mem_criticalCellsOfCard_iff.mp hσ
        obtain ⟨S, rfl⟩ := c4MapCell_surjective k e σ; rw [c4MapCell_card] at hc
        exact h4 S (by omega) ((hP S).mp hcr)
    rw [morseRank_def, hcc, Finset.card_empty]
  by_cases hwin : @LT.lt _ ord0₂.toLT (m₀ + 1) (m₀ + 3)
  · have hP : ∀ S, IsCriticalCell A (c4MapCell k e S) ↔
        (¬ (m₀ + 1 ∈ S ∧ m₀ + 3 ∈ S) ∧ S ≠ {m₀, m₀ + 1, m₀ + 2} ∧ S ≠ {m₀, m₀ + 2}) :=
      fun S ↦ by
        have hT := isCriticalCell_trimmed_c4Map_iff k e ord₁ ord₂ S
        dsimp only at hT; rw [hT]; split_ifs with h
        · rfl
        · exact absurd hwin h
    refine ⟨?_, ?_, ?_, ?_, hzero _ hP (fun S ↦ (fin4_trimmed_crit_win S m₀).2.2.2.2.1)⟩
    · rw [hrank 0 {∅} fun S ↦ by rw [hP]; exact (fin4_trimmed_crit_win S m₀).1]; decide
    · rw [hrank 1 {{0},{1},{2},{3}} fun S ↦ by
        rw [hP]; exact (fin4_trimmed_crit_win S m₀).2.1]; decide
    · rw [hrank 2 {{0,1},{1,2},{2,3},{0,3}} fun S ↦ by
        rw [hP]; exact (fin4_trimmed_crit_win S m₀).2.2.1]; decide
    · rw [hrank 3 {{m₀, m₀ + 2, m₀ + 3}} fun S ↦ by
        rw [hP]; exact (fin4_trimmed_crit_win S m₀).2.2.2.1]; simp
  · have hP : ∀ S, IsCriticalCell A (c4MapCell k e S) ↔
        (¬ (m₀ + 1 ∈ S ∧ m₀ + 3 ∈ S) ∧ S ≠ {m₀, m₀ + 2, m₀ + 3} ∧ S ≠ {m₀, m₀ + 2}) :=
      fun S ↦ by
        have hT := isCriticalCell_trimmed_c4Map_iff k e ord₁ ord₂ S
        dsimp only at hT; rw [hT]; split_ifs with h
        · exact absurd h hwin
        · rfl
    refine ⟨?_, ?_, ?_, ?_, hzero _ hP (fun S ↦ (fin4_trimmed_crit_lose S m₀).2.2.2.2.1)⟩
    · rw [hrank 0 {∅} fun S ↦ by rw [hP]; exact (fin4_trimmed_crit_lose S m₀).1]; decide
    · rw [hrank 1 {{0},{1},{2},{3}} fun S ↦ by
        rw [hP]; exact (fin4_trimmed_crit_lose S m₀).2.1]; decide
    · rw [hrank 2 {{0,1},{1,2},{2,3},{0,3}} fun S ↦ by
        rw [hP]; exact (fin4_trimmed_crit_lose S m₀).2.2.1]; decide
    · rw [hrank 3 {{m₀, m₀ + 1, m₀ + 2}} fun S ↦ by
        rw [hP]; exact (fin4_trimmed_crit_lose S m₀).2.2.2.1]; simp

/-- Distinct `cellLcm` across adjacent critical cells of `trimmedLyubeznikMatching` for
`c4RenameIdeal k e` under **any** `(ord₁, ord₂)`. -/
theorem trimmedLyubeznik_c4Map_cellLcm_ne {V k : Type u} [CommRing k] [Nontrivial k] [Finite V]
    (e : Fin 4 ≃ V) (ord₁ ord₂ : LinearOrder (minimalMonomialGenFinset (c4RenameIdeal k e)))
    (n : ℕ)
    (σ : MorseBasisIdx (c4RenameIdeal k e)
      (trimmedLyubeznikMatching (c4RenameIdeal k e) ord₁ ord₂) (n + 1))
    (τ : MorseBasisIdx (c4RenameIdeal k e)
      (trimmedLyubeznikMatching (c4RenameIdeal k e) ord₁ ord₂) n) :
    cellLcm σ.1 ≠ cellLcm τ.1 := fun heq ↦ by
  let ord0₁ := @linearOrderOfEquiv _ _ ord₁ (c4MapGenEquiv k e).symm
  let ord0₂ := @linearOrderOfEquiv _ _ ord₂ (c4MapGenEquiv k e).symm
  let m₀ := @Finset.min' (Fin 4) ord0₁ Finset.univ Finset.univ_nonempty
  obtain ⟨S, hS⟩ := c4MapCell_surjective k e σ.1; obtain ⟨T, hT⟩ := c4MapCell_surjective k e τ.1
  have hSc : S.card = n + 1 := by rw [← c4MapCell_card k e S, ← hS, σ.2.1]
  have hTc : T.card = n := by rw [← c4MapCell_card k e T, ← hT, τ.2.1]
  rw [hS, hT, c4Map_cellLcm_eq_iff, ← c4Cover_eq_cycleCover, ← c4Cover_eq_cycleCover] at heq
  have hS_crit := (isCriticalCell_trimmed_c4Map_iff k e ord₁ ord₂ S).mp (hS ▸ σ.2.2)
  have hT_crit := (isCriticalCell_trimmed_c4Map_iff k e ord₁ ord₂ T).mp (hT ▸ τ.2.2)
  split_ifs at hS_crit hT_crit
  · have h1 := (fin4_trimmed_crit_win S m₀).2.2.2.2.2 hS_crit
    have h2 := (fin4_trimmed_crit_win T m₀).2.2.2.2.2 hT_crit
    have hce := congrArg Finset.card heq; split_ifs at h1 h2 <;> omega
  · have h1 := (fin4_trimmed_crit_lose S m₀).2.2.2.2.2 hS_crit
    have h2 := (fin4_trimmed_crit_lose T m₀).2.2.2.2.2 hT_crit
    have hce := congrArg Finset.card heq; split_ifs at h1 h2 <;> omega

/-- Universal minimality of the trimmed Lyubeznik graded resolution of `c4RenameIdeal k e` for
**any** field `k : Type u`, **any** vertex type `V : Type u`, and **any** total orders
`(ord₁, ord₂)`. -/
theorem trimmedLyubeznikGradedResolution_c4Map_isMinimal {V k : Type u} [Field k] [Finite V]
    (e : Fin 4 ≃ V) (hI : IsMonomialIdeal (c4RenameIdeal k e))
    (ord₁ ord₂ : LinearOrder (minimalMonomialGenFinset (c4RenameIdeal k e))) :
    (trimmedLyubeznikGradedResolution hI ord₁ ord₂).IsMinimal := by
  rw [trimmedLyubeznikGradedResolution_def]
  exact morseGradedResolution_isMinimal_of_cellLcm_ne hI ord₁
    (isHomogeneousAcyclicMatching_trimmedLyubeznikMatching _ _ _)
    (trimmedLyubeznik_c4Map_cellLcm_ne e ord₁ ord₂)

end UniversalTrimmedC4

/-! ### 3. Specializations to `(cycleGraph 4).edgeIdeal k` (`main.tex:475`) -/

section CycleGraphFourSpecializations

private lemma c4RenameIdeal_refl (k : Type*) [CommRing k] :
    c4RenameIdeal k (Equiv.refl (Fin 4)) = (cycleGraph 4).edgeIdeal k := by
  rw [c4RenameIdeal_def]; simp

private lemma trimmed_isMinimal_of_ideal_eq {V k : Type u} [Field k] [Finite V]
    {I J : Ideal (MvPolynomial V k)} (hIJ : I = J)
    (hI : IsMonomialIdeal I) (hJ : IsMonomialIdeal J)
    (ord₁ ord₂ : LinearOrder (minimalMonomialGenFinset J))
    (hall : ∀ o₁ o₂ : LinearOrder (minimalMonomialGenFinset I),
      (trimmedLyubeznikGradedResolution hI o₁ o₂).IsMinimal) :
    (trimmedLyubeznikGradedResolution hJ ord₁ ord₂).IsMinimal := by
  subst hIJ; exact hall ord₁ ord₂

private lemma morseRank_trimmed_of_ideal_eq {V k : Type*} [CommRing k] [Nontrivial k] [Finite V]
    {I J : Ideal (MvPolynomial V k)} (hIJ : I = J)
    (ord₁ ord₂ : LinearOrder (minimalMonomialGenFinset J))
    (hall : ∀ o₁ o₂ : LinearOrder (minimalMonomialGenFinset I),
      morseRank I (trimmedLyubeznikMatching I o₁ o₂) 0 = 1 ∧
      morseRank I (trimmedLyubeznikMatching I o₁ o₂) 1 = 4 ∧
      morseRank I (trimmedLyubeznikMatching I o₁ o₂) 2 = 4 ∧
      morseRank I (trimmedLyubeznikMatching I o₁ o₂) 3 = 1 ∧
      ∀ i, 4 ≤ i → morseRank I (trimmedLyubeznikMatching I o₁ o₂) i = 0) :
    morseRank J (trimmedLyubeznikMatching J ord₁ ord₂) 0 = 1 ∧
    morseRank J (trimmedLyubeznikMatching J ord₁ ord₂) 1 = 4 ∧
    morseRank J (trimmedLyubeznikMatching J ord₁ ord₂) 2 = 4 ∧
    morseRank J (trimmedLyubeznikMatching J ord₁ ord₂) 3 = 1 ∧
    ∀ i, 4 ≤ i → morseRank J (trimmedLyubeznikMatching J ord₁ ord₂) i = 0 := by
  subst hIJ; exact hall ord₁ ord₂

/-- Main Theorem (`main.tex:475`): for **any** total orders `ord₁` and `ord₂` on
`𝒢((cycleGraph 4).edgeIdeal k)`, the trimmed Lyubeznik graded resolution over any field `k : Type`
is minimal. -/
theorem trimmedLyubeznikGradedResolution_cycleGraph_four_isMinimal (k : Type) [Field k]
    (hI : IsMonomialIdeal ((cycleGraph 4).edgeIdeal k))
    (ord₁ ord₂ : LinearOrder (minimalMonomialGenFinset ((cycleGraph 4).edgeIdeal k))) :
    (trimmedLyubeznikGradedResolution hI ord₁ ord₂).IsMinimal :=
  trimmed_isMinimal_of_ideal_eq (c4RenameIdeal_refl k)
    (isMonomialIdeal_c4RenameIdeal k (Equiv.refl (Fin 4))) hI ord₁ ord₂
    fun o₁ o₂ ↦ trimmedLyubeznikGradedResolution_c4Map_isMinimal (Equiv.refl (Fin 4)) _ o₁ o₂

/-- Universal Morse ranks `[1, 4, 4, 1, 0]` of the trimmed Lyubeznik resolution of
`(cycleGraph 4).edgeIdeal k` for **any** commutative ring `[CommRing k] [Nontrivial k]` and
**any** total orders `(ord₁, ord₂)`. -/
theorem morseRank_trimmedLyubeznik_cycleGraph_four (k : Type*) [CommRing k] [Nontrivial k]
    (ord₁ ord₂ : LinearOrder (minimalMonomialGenFinset ((cycleGraph 4).edgeIdeal k))) :
    let I := (cycleGraph 4).edgeIdeal k; let A := trimmedLyubeznikMatching I ord₁ ord₂
    morseRank I A 0 = 1 ∧ morseRank I A 1 = 4 ∧ morseRank I A 2 = 4 ∧
      morseRank I A 3 = 1 ∧ (∀ i, 4 ≤ i → morseRank I A i = 0) :=
  morseRank_trimmed_of_ideal_eq (c4RenameIdeal_refl k) ord₁ ord₂
    (morseRank_trimmedLyubeznik_c4Map k (Equiv.refl (Fin 4)))

/-- Universe-polymorphic form of `trimmedLyubeznikGradedResolution_cycleGraph_four_isMinimal` for
any field `k : Type u` via `ULift.{u} (Fin 4)`. -/
theorem trimmedLyubeznikGradedResolution_cycleGraph_four_isMinimal_ulift (k : Type u) [Field k]
    (ord₁ ord₂ : LinearOrder (minimalMonomialGenFinset
      (c4RenameIdeal k (Equiv.ulift.{u}.symm : Fin 4 ≃ ULift.{u} (Fin 4))))) :
    (trimmedLyubeznikGradedResolution
      (isMonomialIdeal_c4RenameIdeal k (Equiv.ulift.{u}.symm : Fin 4 ≃ ULift.{u} (Fin 4)))
      ord₁ ord₂).IsMinimal :=
  trimmedLyubeznikGradedResolution_c4Map_isMinimal _ _ ord₁ ord₂

end CycleGraphFourSpecializations

end Papers.arxiv_2307_03633
