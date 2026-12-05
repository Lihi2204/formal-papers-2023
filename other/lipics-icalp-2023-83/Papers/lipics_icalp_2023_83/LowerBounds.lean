module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Iyer and Michael Whitmeyer,
   "Searching for Regularity in Bounded Functions", lipics-icalp-2023-83, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2023.83. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_icalp_2023_83.Defs
public import Papers.lipics_icalp_2023_83.SubspaceFourier
import CslibFrontier.Foundations.BooleanAnalysis.Degree
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower Bounds on Regularity Codimension

This module formalizes Section 5.1, Appendix A.2, and Appendix C.1 of Iyer and Whitmeyer
(*Searching for Regularity in Bounded Functions*, LIPIcs ICALP 2023):

- **Observation 25** (`obs25_weightOne_cosets`, `obs25_nonzero_weightOne`): for `W ⊕ V⊥ = 𝔽₂ⁿ`
  with `codim(V) = C`, at least `n - C` cosets `u + V⊥` (`u ∈ W`) contain a weight-1 vector, and
  at least `n - 2C` contain a unique weight-1 vector (and whenever `2C < n`, at least one nonzero
  `γ ∈ W` has a unique weight-1 vector in `γ + V⊥`).
- **Lemma 26** (`lemma26_degreeOne_lower`): the homogeneous degree-1 function
  `f(x) = n⁻¹ ∑ᵢ (-1)^{xᵢ}` satisfies `r(f, δ) ≥ (n + 1) / 2 ≥ n / 2` for all `0 ≤ δ < 1 / n`.
- **Lemma 27** (`lemma27_degree_d_lower`): for `d ≥ 3` and `0 ≤ δ < C(n, d)⁻¹`, there exists a
  degree-`d` bounded function `f : 𝔽₂ⁿ → [-1, 1]` with `r(f, δ) ≥ n - 2 d n^{1 / (d - 1)}`.
-/

public section

namespace Papers.lipics_icalp_2023_83

open Cslib Cslib.BitString Finset Module
open scoped BigOperators

section Helpers

private theorem bit_eq_sum_single {n : ℕ} (x : BitString n) :
    x = ∑ i : Fin n, x i • Pi.single i true := by
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · rw [Pi.smul_apply, smul_eq_mul, Pi.single_eq_same]
    cases x j <;> rfl
  · intro i _ hij
    rw [Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hij.symm]
    cases x i <;> rfl
  · intro hj
    exact absurd (Finset.mem_univ j) hj

private theorem finrank_top_bitString (n : ℕ) :
    finrank Bool (⊤ : Submodule Bool (BitString n)) = n := by
  rw [← finrank_submoduleZModIso, map_top, finrank_top, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin]

private theorem finrank_sup_le_bool {n : ℕ} (A B : Submodule Bool (BitString n)) :
    finrank Bool ↥(A ⊔ B) ≤ finrank Bool ↥A + finrank Bool ↥B :=
  Nat.le.intro (finrank_sup_add_finrank_inf_bool A B)

private theorem finrank_span_singleton_le_bool {n : ℕ} (a : BitString n) :
    finrank Bool (Submodule.span Bool ({a} : Set (BitString n))) ≤ 1 := by
  classical
  let S := Submodule.span Bool ({a} : Set (BitString n))
  have hsub : ∀ x ∈ S, x = 0 ∨ x = a := fun x hx => by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx
    cases c
    · left; exact hc.symm.trans (by simp [show (false : Bool) = 0 from rfl])
    · right; exact hc.symm.trans (by simp [show (true : Bool) = 1 from rfl])
  have hcard : Nat.card S ≤ 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hsub_fin : (Finset.univ.filter fun x : BitString n => x ∈ S) ⊆ ({0, a} : Finset _) := by
      intro x hx
      rw [Finset.mem_filter] at hx
      rcases hsub x hx.2 with rfl | rfl <;> simp
    exact (Finset.card_le_card hsub_fin).trans Finset.card_le_two
  rw [natCard_submodule_bool] at hcard
  have hpow : 2 ^ finrank Bool S ≤ 2 ^ 1 := by simpa using hcard
  exact Nat.pow_le_pow_iff_right (by norm_num : 1 < 2) |>.mp hpow

private theorem finrank_span_finset_le_bool {n : ℕ} (A : Finset (BitString n)) :
    finrank Bool (Submodule.span Bool (A : Set (BitString n))) ≤ #A := by
  classical
  induction A using Finset.induction_on with
  | empty => rw [Finset.coe_empty, Submodule.span_empty, finrank_bot, Finset.card_empty]
  | @insert a s has ih =>
    rw [Finset.coe_insert, Submodule.span_insert, Finset.card_insert_of_notMem has, add_comm (#s) 1]
    refine (finrank_sup_le_bool _ _).trans ?_
    exact Nat.add_le_add (finrank_span_singleton_le_bool a) ih

theorem weight_eq_one_iff_exists_single {n : ℕ} (v : BitString n) :
    weight v = 1 ↔ ∃ i : Fin n, v = Pi.single i true := by
  constructor
  · intro hv
    rw [← card_vecSupport, Finset.card_eq_one] at hv
    obtain ⟨i, hi⟩ := hv
    refine ⟨i, ?_⟩
    rw [← ofFinset_vecSupport v, hi, ofFinset_singleton]
  · rintro ⟨i, rfl⟩
    rw [← card_vecSupport, vecSupport_single, Finset.card_singleton]

theorem vecFourierCoeff_vecChi {ι : Type*} [Fintype ι] [DecidableEq ι] (γ β : ι → Bool) :
    vecFourierCoeff (vecChi γ) β = if γ = β then 1 else 0 := by
  classical
  have h : (fun x : ι → Bool => vecChi γ x * vecChi β x) = fun x => vecChi (γ + β) x :=
    funext fun x => (vecChi_add_left γ β x).symm
  rw [vecFourierCoeff_eq_expect, h]
  have htop : (Finset.univ : Finset (ι → Bool)) = submoduleFinset (⊤ : Submodule Bool (ι →
    Bool)) := by
    ext x; simp
  rw [htop]
  have hexp := expect_vecChi_submodule (⊤ : Submodule Bool (ι → Bool)) (γ + β)
  have horth : γ + β ∈ orthogonal (⊤ : Submodule Bool (ι → Bool)) ↔ γ = β := by
    rw [mem_orthogonal]
    constructor
    · intro h0
      have hsum : γ + β = 0 := funext fun i => by
        have hdot := h0 (Pi.single i true) trivial
        rwa [single_dotProduct] at hdot
      have := congrArg (· + β) hsum
      simpa [add_assoc, BitString.add_self] using this
    · rintro rfl x _
      simp [BitString.add_self]
  convert (by simpa [horth] using hexp)

/-- Any `Bool`-submodule `P` of `BitString n` admits a coordinate subspace complement `span(J)`
of size `#J = n - finrank Bool P`. -/
theorem exists_subset_isCompl_coordSubspace (n : ℕ) (P : Submodule Bool (BitString n)) :
    ∃ J : Finset (Fin n), IsCompl (coordSubspace J) P ∧ #J = n - finrank Bool P := by
  classical
  let valid : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun J => Disjoint (coordSubspace J) P
  have hne : valid.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    have hbot : coordSubspace (∅ : Finset (Fin n)) = ⊥ := by
      ext x
      simp [mem_coordSubspace, funext_iff, show (0 : Bool) = false from rfl]
    rw [hbot]
    exact disjoint_bot_left⟩⟩
  obtain ⟨J, hJ_mem, hJ_max⟩ := Finset.exists_max_image valid Finset.card hne
  have hdisj : Disjoint (coordSubspace J) P := (Finset.mem_filter.mp hJ_mem).2
  have hsingle_mem : ∀ i : Fin n,
      (Pi.single i true : BitString n) ∈ coordSubspace J ⊔ P := by
    intro i
    by_cases hi : i ∈ J
    · exact Submodule.mem_sup_left (single_mem_coordSubspace hi)
    · have hnot_mem : insert i J ∉ valid := fun hmem => by
        have hle := hJ_max (insert i J) hmem
        rw [Finset.card_insert_of_notMem hi] at hle
        omega
      rw [Finset.mem_filter] at hnot_mem
      have hnot_disj : ¬ Disjoint (coordSubspace (insert i J)) P := fun hd =>
        hnot_mem ⟨Finset.mem_univ _, hd⟩
      rw [Submodule.disjoint_def] at hnot_disj
      push Not at hnot_disj
      obtain ⟨x, hx_ins, hx_P, hx_ne⟩ := hnot_disj
      have hxi : x i = true := by
        by_contra hfalse
        have hxf : x i = false := Bool.eq_false_of_not_eq_true hfalse
        have hx_J : x ∈ coordSubspace J := fun j hj => by
          by_cases hji : j = i
          · subst hji; exact hxf
          · exact hx_ins j (by simp [Finset.mem_insert, hji, hj])
        exact hx_ne (Submodule.disjoint_def.mp hdisj x hx_J hx_P)
      let y : BitString n := fun j => if j = i then false else x j
      have hy_J : y ∈ coordSubspace J := fun j hj => by
        dsimp only [y]
        split_ifs with hji
        · rfl
        · exact hx_ins j (by simp [Finset.mem_insert, hji, hj])
      have hsum : y + x = Pi.single i true := by
        funext j
        rw [Pi.add_apply]
        by_cases hji : j = i
        · subst hji
          simp [y, hxi, Bool.add_eq_xor]
        · simp [y, hji, Bool.add_eq_xor, show (0 : Bool) = false from rfl]
      exact Submodule.mem_sup.mpr ⟨y, hy_J, x, hx_P, hsum⟩
  have hcodisj : Codisjoint (coordSubspace J) P := by
    rw [codisjoint_iff, eq_top_iff]
    intro x _
    rw [bit_eq_sum_single x]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ (x i) (hsingle_mem i)
  have hcompl : IsCompl (coordSubspace J) P := isCompl_iff.mpr ⟨hdisj, hcodisj⟩
  refine ⟨J, hcompl, ?_⟩
  have hPle : finrank Bool P ≤ n := by
    simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le P
  have hdim := finrank_sup_add_finrank_inf_bool (coordSubspace J) P
  rw [hcompl.codisjoint.eq_top, hcompl.disjoint.eq_bot, finrank_bot, add_zero,
    finrank_top_bitString, finrank_coordSubspace] at hdim
  exact Nat.eq_sub_of_add_eq hdim.symm

end Helpers

/-! ### Observation 25 and Lemma 26 -/

section DegreeOneLower

/-- Number of weight-1 vectors in the coset `u + V⊥`. -/
@[expose] noncomputable def wt1CosetCount {n : ℕ} (V : Submodule Bool (BitString n))
    (u : BitString n) : ℕ := by
  classical
  exact #(Finset.univ.filter fun v : BitString n => weight v = 1 ∧ u + v ∈ orthogonal V)

theorem exists_single_of_one_le_wt1CosetCount {n : ℕ} {V : Submodule Bool (BitString n)}
    {u : BitString n} (h : 1 ≤ wt1CosetCount V u) :
    ∃ i : Fin n, u + Pi.single i true ∈ orthogonal V := by
  classical
  change 1 ≤ #(Finset.univ.filter fun v : BitString n => weight v = 1 ∧ u + v ∈ orthogonal V)
    at h
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one h)
  rw [Finset.mem_filter] at hv
  obtain ⟨i, rfl⟩ := (weight_eq_one_iff_exists_single v).mp hv.2.1
  exact ⟨i, hv.2.2⟩

private theorem exists_unique_decomp_of_isCompl {n : ℕ} {V W : Submodule Bool (BitString n)}
    (hW : IsCompl W (orthogonal V)) (x : BitString n) :
    ∃! u : BitString n, u ∈ W ∧ u + x ∈ orthogonal V := by
  have hx : x ∈ W ⊔ orthogonal V := hW.codisjoint.eq_top ▸ Submodule.mem_top
  obtain ⟨u, huW, v, hvV, huv⟩ := Submodule.mem_sup.mp hx
  refine ⟨u, ⟨huW, ?_⟩, fun u' ⟨hu'W, hu'V⟩ => ?_⟩
  · have : u + x = v := by
      calc
        u + x = u + (u + v) := by rw [huv]
        _ = (u + u) + v := by abel
        _ = v := by simp [BitString.add_self]
    exact this ▸ hvV
  · have hmemW : u' + u ∈ W := W.add_mem hu'W huW
    have hmemV : u' + u ∈ orthogonal V := by
      have h1 : u' + x ∈ orthogonal V := hu'V
      have h2 : u + x ∈ orthogonal V := by
        have : u + x = v := by rw [← huv, ← add_assoc, BitString.add_self, zero_add]
        exact this ▸ hvV
      have hsum := (orthogonal V).add_mem h1 h2
      have heq : (u' + x) + (u + x) = u' + u := by
        calc
          (u' + x) + (u + x) = (u' + u) + (x + x) := by abel
          _ = u' + u := by simp [BitString.add_self]
      exact heq ▸ hsum
    have hbot : u' + u = 0 := Submodule.disjoint_def.mp hW.disjoint _ hmemW hmemV
    have := congrArg (· + u) hbot
    simpa [add_assoc, BitString.add_self] using this

/-- **Observation 25**: If `W ⊕ V⊥ = 𝔽₂ⁿ` with `codim(V) = C`, then at least `n - C` cosets
`u + V⊥` (`u ∈ W`) contain a weight-1 vector, and at least `n - 2C` contain a unique weight-1
vector. -/
theorem obs25_weightOne_cosets {n : ℕ} {V W : Submodule Bool (BitString n)}
    (hW : IsCompl W (orthogonal V)) :
    let S := (submoduleFinset W).filter fun u => 1 ≤ wt1CosetCount V u
    let S₁ := S.filter fun u => wt1CosetCount V u = 1
    n - (n - finrank Bool V) ≤ #S ∧ n - 2 * (n - finrank Bool V) ≤ #S₁ := by
  classical
  dsimp only
  let S := (submoduleFinset W).filter fun u => 1 ≤ wt1CosetCount V u
  let S₁ := S.filter fun u => wt1CosetCount V u = 1
  have hdim_le : finrank Bool V ≤ n := by
    simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le V
  have horth_dim : finrank Bool (orthogonal V) = n - finrank Bool V := by
    have h := finrank_orthogonal_add_finrank_bool V
    rw [Fintype.card_fin] at h
    exact Nat.eq_sub_of_add_eq h
  let proj : BitString n → BitString n := fun x =>
    (exists_unique_decomp_of_isCompl hW x).exists.choose
  have hproj_mem : ∀ x, proj x ∈ W ∧ proj x + x ∈ orthogonal V := fun x =>
    (exists_unique_decomp_of_isCompl hW x).exists.choose_spec
  have hproj_uniq : ∀ x u, u ∈ W → u + x ∈ orthogonal V → u = proj x := fun x u huW huV =>
    (exists_unique_decomp_of_isCompl hW x).unique ⟨huW, huV⟩ (hproj_mem x)
  have hproj_S : ∀ i : Fin n, proj (Pi.single i true) ∈ S := fun i => by
    rw [Finset.mem_filter, mem_submoduleFinset]
    refine ⟨(hproj_mem _).1, Finset.card_pos.mpr ⟨Pi.single i true, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (weight_eq_one_iff_exists_single _).mpr ⟨i, rfl⟩,
        (hproj_mem _).2⟩⟩⟩
  have hspan_top : Submodule.span Bool (S : Set (BitString n)) ⊔ orthogonal V = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rw [bit_eq_sum_single x]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ (x i) ?_
    let u := proj (Pi.single i true)
    have hu_span : u ∈ Submodule.span Bool (S : Set (BitString n)) :=
      Submodule.subset_span (by exact_mod_cast hproj_S i)
    have hv_orth : u + Pi.single i true ∈ orthogonal V := (hproj_mem _).2
    have hsum : u + (u + Pi.single i true) = Pi.single i true := by
      rw [← add_assoc, BitString.add_self, zero_add]
    exact Submodule.mem_sup.mpr ⟨u, hu_span, u + Pi.single i true, hv_orth, hsum⟩
  have hS_lb : n ≤ #S + (n - finrank Bool V) := by
    have h1 := finrank_sup_le_bool (Submodule.span Bool (S : Set (BitString n))) (orthogonal V)
    rw [hspan_top, finrank_top_bitString, horth_dim] at h1
    exact h1.trans (Nat.add_le_add_right (finrank_span_finset_le_bool S) _)
  have hfiber : ∀ u ∈ S,
      #(Finset.univ.filter fun i : Fin n => proj (Pi.single i true) = u) = wt1CosetCount V u := by
    intro u hu
    rw [Finset.mem_filter, mem_submoduleFinset] at hu
    refine Finset.card_bij (fun i _ => (Pi.single i true : BitString n)) ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_filter] at hi ⊢
      refine ⟨Finset.mem_univ _, (weight_eq_one_iff_exists_single _).mpr ⟨i, rfl⟩, ?_⟩
      rw [← hi.2]
      exact (hproj_mem _).2
    · intro i₁ _ i₂ _ hi
      by_contra hne
      have hval := congrArg (fun f : BitString n => f i₁) hi
      simp [hne] at hval
    · intro v hv
      rw [Finset.mem_filter] at hv
      obtain ⟨i, rfl⟩ := (weight_eq_one_iff_exists_single v).mp hv.2.1
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      exact (hproj_uniq _ u hu.1 hv.2.2).symm
  have hsum_eq : ∑ u ∈ S, wt1CosetCount V u = n := by
    have h1 := Finset.card_eq_sum_card_fiberwise (f := fun i : Fin n => proj (Pi.single i true))
      (s := Finset.univ) (t := S) (fun i _ => hproj_S i)
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    exact (Finset.sum_congr rfl fun u hu => (hfiber u hu).symm).trans h1.symm
  have hsplit : ∑ u ∈ S, wt1CosetCount V u =
      ∑ u ∈ S₁, wt1CosetCount V u + ∑ u ∈ S \ S₁, wt1CosetCount V u := by
    have hsub : S₁ ⊆ S := Finset.filter_subset _ _
    rw [← Finset.sum_sdiff hsub, add_comm]
  have hS1_sum : ∑ u ∈ S₁, wt1CosetCount V u = #S₁ := by
    have hconst : ∑ u ∈ S₁, wt1CosetCount V u = ∑ _u ∈ S₁, 1 :=
      Finset.sum_congr rfl fun u hu => (Finset.mem_filter.mp hu).2
    rw [hconst, Finset.sum_const, smul_eq_mul, mul_one]
  have hS_rem : 2 * (#S - #S₁) ≤ ∑ u ∈ S \ S₁, wt1CosetCount V u := by
    have hge2 : ∀ u ∈ S \ S₁, 2 ≤ wt1CosetCount V u := fun u hu => by
      rw [Finset.mem_sdiff] at hu
      have hge1 : 1 ≤ wt1CosetCount V u := (Finset.mem_filter.mp hu.1).2
      have hne1 : wt1CosetCount V u ≠ 1 := fun h => hu.2 (Finset.mem_filter.mpr ⟨hu.1, h⟩)
      omega
    have hcard : #(S \ S₁) = #S - #S₁ := Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
    calc
      2 * (#S - #S₁) = ∑ _u ∈ S \ S₁, 2 := by rw [Finset.sum_const, hcard, smul_eq_mul, mul_comm]
      _ ≤ ∑ u ∈ S \ S₁, wt1CosetCount V u := Finset.sum_le_sum hge2
  have hS1_card_le : #S₁ ≤ #S := Finset.card_le_card (Finset.filter_subset _ _)
  have hS_ge : n - (n - finrank Bool V) ≤ #S := Nat.sub_le_of_le_add hS_lb
  have hS1_ge : n - 2 * (n - finrank Bool V) ≤ #S₁ := by
    set C := n - finrank Bool V
    have hC_lb : n ≤ #S + C := hS_lb
    have hrem : #S₁ + 2 * (#S - #S₁) ≤ n := by omega
    omega
  exact ⟨hS_ge, hS1_ge⟩

/-- Sharp nonzero consequence of Observation 25: whenever `2 * codim(V) < n`, any complement `W`
of `V⊥` contains a *nonzero* vector `γ ∈ W` whose coset `γ + V⊥` contains a unique weight-1
vector. -/
theorem obs25_nonzero_weightOne {n : ℕ} {V W : Submodule Bool (BitString n)}
    (hW : IsCompl W (orthogonal V)) (hcodim : 2 * (n - finrank Bool V) < n) :
    ∃ γ ∈ W, γ ≠ 0 ∧ wt1CosetCount V γ = 1 := by
  classical
  let S := (submoduleFinset W).filter fun u => 1 ≤ wt1CosetCount V u
  let S₁ := S.filter fun u => wt1CosetCount V u = 1
  let S₀ := S.erase 0
  let S₁₀ := S₁.erase 0
  have hdim_le : finrank Bool V ≤ n := by
    simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le V
  have hobs := obs25_weightOne_cosets hW
  dsimp only at hobs
  by_cases h0 : (0 : BitString n) ∈ S
  · have horth_dim : finrank Bool (orthogonal V) = n - finrank Bool V := by
      have h := finrank_orthogonal_add_finrank_bool V
      rw [Fintype.card_fin] at h
      exact Nat.eq_sub_of_add_eq h
    let proj : BitString n → BitString n := fun x =>
      (exists_unique_decomp_of_isCompl hW x).exists.choose
    have hproj_mem : ∀ x, proj x ∈ W ∧ proj x + x ∈ orthogonal V := fun x =>
      (exists_unique_decomp_of_isCompl hW x).exists.choose_spec
    have hproj_uniq : ∀ x u, u ∈ W → u + x ∈ orthogonal V → u = proj x := fun x u huW huV =>
      (exists_unique_decomp_of_isCompl hW x).unique ⟨huW, huV⟩ (hproj_mem x)
    have hproj_S : ∀ i : Fin n, proj (Pi.single i true) ∈ S := fun i => by
      rw [Finset.mem_filter, mem_submoduleFinset]
      refine ⟨(hproj_mem _).1, Finset.card_pos.mpr ⟨Pi.single i true, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (weight_eq_one_iff_exists_single _).mpr ⟨i, rfl⟩,
          (hproj_mem _).2⟩⟩⟩
    have hspan_S0 : Submodule.span Bool (S₀ : Set (BitString n)) =
        Submodule.span Bool (S : Set (BitString n)) := by
      refine le_antisymm (Submodule.span_mono (Finset.erase_subset 0 S)) ?_
      rw [Submodule.span_le]
      intro u hu
      by_cases hu0 : u = 0
      · subst hu0; exact Submodule.zero_mem _
      · exact Submodule.subset_span (by exact_mod_cast Finset.mem_erase.mpr ⟨hu0, hu⟩)
    have hspan_top : Submodule.span Bool (S₀ : Set (BitString n)) ⊔ orthogonal V = ⊤ := by
      rw [hspan_S0, eq_top_iff]
      intro x _
      rw [bit_eq_sum_single x]
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ (x i) ?_
      let u := proj (Pi.single i true)
      have hu_span : u ∈ Submodule.span Bool (S : Set (BitString n)) :=
        Submodule.subset_span (by exact_mod_cast hproj_S i)
      have hsum : u + (u + Pi.single i true) = Pi.single i true := by
        rw [← add_assoc, BitString.add_self, zero_add]
      exact Submodule.mem_sup.mpr ⟨u, hu_span, u + Pi.single i true, (hproj_mem _).2, hsum⟩
    have hS0_lb : n ≤ #S₀ + (n - finrank Bool V) := by
      have h1 := finrank_sup_le_bool (Submodule.span Bool (S₀ : Set (BitString n))) (orthogonal V)
      rw [hspan_top, finrank_top_bitString, horth_dim] at h1
      exact h1.trans (Nat.add_le_add_right (finrank_span_finset_le_bool S₀) _)
    have hfiber : ∀ u ∈ S,
        #(Finset.univ.filter fun i : Fin n => proj (Pi.single i true) = u) = wt1CosetCount V u := by
      intro u hu
      rw [Finset.mem_filter, mem_submoduleFinset] at hu
      refine Finset.card_bij (fun i _ => (Pi.single i true : BitString n)) ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_filter] at hi ⊢
        refine ⟨Finset.mem_univ _, (weight_eq_one_iff_exists_single _).mpr ⟨i, rfl⟩, ?_⟩
        rw [← hi.2]
        exact (hproj_mem _).2
      · intro i₁ _ i₂ _ hi
        by_contra hne
        have hval := congrArg (fun f : BitString n => f i₁) hi
        simp [hne] at hval
      · intro v hv
        rw [Finset.mem_filter] at hv
        obtain ⟨i, rfl⟩ := (weight_eq_one_iff_exists_single v).mp hv.2.1
        refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        exact (hproj_uniq _ u hu.1 hv.2.2).symm
    have hsum_eq : ∑ u ∈ S, wt1CosetCount V u = n := by
      have h1 := Finset.card_eq_sum_card_fiberwise (f := fun i : Fin n => proj (Pi.single i true))
        (s := Finset.univ) (t := S) (fun i _ => hproj_S i)
      simp only [Finset.card_univ, Fintype.card_fin] at h1
      exact (Finset.sum_congr rfl fun u hu => (hfiber u hu).symm).trans h1.symm
    have hsum_erase : wt1CosetCount V 0 + ∑ u ∈ S₀, wt1CosetCount V u = n :=
      (Finset.add_sum_erase S (wt1CosetCount V) h0).trans hsum_eq
    have hwt0 : 1 ≤ wt1CosetCount V 0 := (Finset.mem_filter.mp h0).2
    have hS10_sub : S₁₀ ⊆ S₀ := Finset.erase_subset_erase 0 (Finset.filter_subset _ _)
    have hsplit : ∑ u ∈ S₀, wt1CosetCount V u =
        ∑ u ∈ S₁₀, wt1CosetCount V u + ∑ u ∈ S₀ \ S₁₀, wt1CosetCount V u := by
      rw [← Finset.sum_sdiff hS10_sub, add_comm]
    have hS10_sum : ∑ u ∈ S₁₀, wt1CosetCount V u = #S₁₀ := by
      have hconst : ∑ u ∈ S₁₀, wt1CosetCount V u = ∑ _u ∈ S₁₀, 1 :=
        Finset.sum_congr rfl fun u hu => (Finset.mem_filter.mp (Finset.mem_of_mem_erase hu)).2
      rw [hconst, Finset.sum_const, smul_eq_mul, mul_one]
    have hge2 : ∀ u ∈ S₀ \ S₁₀, 2 ≤ wt1CosetCount V u := fun u hu => by
      rw [Finset.mem_sdiff] at hu
      have hu0 : u ∈ S₀ := hu.1
      have hne0 : u ≠ 0 := (Finset.mem_erase.mp hu0).1
      have huS : u ∈ S := (Finset.mem_erase.mp hu0).2
      have hge1 : 1 ≤ wt1CosetCount V u := (Finset.mem_filter.mp huS).2
      have hne1 : wt1CosetCount V u ≠ 1 := fun h =>
        hu.2 (Finset.mem_erase.mpr ⟨hne0, Finset.mem_filter.mpr ⟨huS, h⟩⟩)
      omega
    have hS0_rem : 2 * (#S₀ - #S₁₀) ≤ ∑ u ∈ S₀ \ S₁₀, wt1CosetCount V u := by
      have hcard : #(S₀ \ S₁₀) = #S₀ - #S₁₀ := Finset.card_sdiff_of_subset hS10_sub
      calc
        2 * (#S₀ - #S₁₀) = ∑ _u ∈ S₀ \ S₁₀, 2 := by
          rw [Finset.sum_const, hcard, smul_eq_mul, mul_comm]
        _ ≤ ∑ u ∈ S₀ \ S₁₀, wt1CosetCount V u := Finset.sum_le_sum hge2
    have hS10_le : #S₁₀ ≤ #S₀ := Finset.card_le_card hS10_sub
    have hS10_pos : 0 < #S₁₀ := by
      set C := n - finrank Bool V
      omega
    obtain ⟨γ, hγ⟩ := Finset.card_pos.mp hS10_pos
    rw [Finset.mem_erase, Finset.mem_filter, Finset.mem_filter, mem_submoduleFinset] at hγ
    exact ⟨γ, hγ.2.1.1, hγ.1, hγ.2.2⟩
  · have hnot0 : (0 : BitString n) ∉ S₁ := fun h => h0 (Finset.filter_subset _ _ h)
    have hS1_pos : 0 < #S₁ := by
      set C := n - finrank Bool V
      have : n - 2 * C ≤ #S₁ := hobs.2
      omega
    obtain ⟨γ, hγ⟩ := Finset.card_pos.mp hS1_pos
    have hγ_ne : γ ≠ 0 := fun heq => hnot0 (heq ▸ hγ)
    rw [Finset.mem_filter, Finset.mem_filter, mem_submoduleFinset] at hγ
    exact ⟨γ, hγ.1.1, hγ_ne, hγ.2⟩

/-- The homogeneous degree-1 bounded function `f(x) = n⁻¹ ∑ᵢ (-1)^{xᵢ}`. -/
@[expose] noncomputable def homogDegOne (n : ℕ) (x : BitString n) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, signVal (x i)

theorem abs_homogDegOne_le_one (n : ℕ) (x : BitString n) : |homogDegOne n x| ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [homogDegOne]
  · rw [homogDegOne, abs_mul, abs_inv, abs_of_nonneg (Nat.cast_nonneg n)]
    have hsum : |∑ i : Fin n, signVal (x i)| ≤ n := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have h1 : ∀ i ∈ (Finset.univ : Finset (Fin n)), |signVal (x i)| = 1 := fun i _ =>
        abs_signVal _
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [inv_mul_le_iff₀ hn_pos, mul_one]
    exact hsum

theorem vecFourierCoeff_homogDegOne (n : ℕ) (γ : BitString n) :
    vecFourierCoeff (homogDegOne n) γ =
      if weight γ = 1 then (n : ℝ)⁻¹ else 0 := by
  classical
  have hf_eq : homogDegOne n = fun x =>
      ∑ i : Fin n, ((n : ℝ)⁻¹ * vecChi (Pi.single i true) x) := funext fun x => by
    rw [homogDegOne, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [vecChi_eq_signVal, single_dotProduct]
  rw [vecFourierCoeff_eq_expect]
  simp_rw [hf_eq, Finset.sum_mul, Finset.expect_sum_comm]
  have hterm : ∀ i : Fin n,
      (𝔼 x : BitString n, (n : ℝ)⁻¹ * vecChi (Pi.single i true) x * vecChi γ x) =
        (n : ℝ)⁻¹ * if (Pi.single i true : BitString n) = γ then 1 else 0 := fun i => by
    have hmul : (fun x : BitString n => (n : ℝ)⁻¹ * vecChi (Pi.single i true) x * vecChi γ x) =
        fun x => (n : ℝ)⁻¹ * (vecChi (Pi.single i true) x * vecChi γ x) := funext fun x => by ring
    rw [hmul, ← Finset.mul_expect]
    have hc := vecFourierCoeff_vecChi (Pi.single i true) γ
    rw [vecFourierCoeff_eq_expect] at hc
    rw [hc]
  simp_rw [hterm, ← Finset.mul_sum]
  by_cases hw : weight γ = 1
  · obtain ⟨i₀, hi₀⟩ := (weight_eq_one_iff_exists_single γ).mp hw
    subst hi₀
    have hsum : (∑ i : Fin n, if (Pi.single i true : BitString n) = Pi.single i₀ true
        then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro i _ hne
        have hneq : (Pi.single i true : BitString n) ≠ Pi.single i₀ true := fun h => by
          have := congrArg (fun f : BitString n => f i) h
          simp [Pi.single_eq_of_ne hne] at this
        simp [hneq]
      · intro hi; exact absurd (Finset.mem_univ i₀) hi
    simp [hw, hsum]
  · have hsum : (∑ i : Fin n, if (Pi.single i true : BitString n) = γ then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hneq : (Pi.single i true : BitString n) ≠ γ := fun h =>
        hw ((weight_eq_one_iff_exists_single γ).mpr ⟨i, h.symm⟩)
      simp [hneq]
    simp [hw, hsum]

theorem totalDegree_homogDegOne_le (n : ℕ) : totalDegree (homogDegOne n) ≤ 1 := by
  rw [totalDegree_le_iff_vecFourierCoeff_eq_zero]
  intro γ hγ
  rw [vecFourierCoeff_homogDegOne]
  split_ifs with hw
  · omega
  · rfl

/-- **Lemma 26**: For `0 ≤ δ < 1 / n`, `homogDegOne n` has degree `≤ 1`, bounded range `[-1, 1]`,
and `r(homogDegOne n, δ) ≥ (n + 1) / 2 ≥ n / 2`. -/
theorem lemma26_degreeOne_lower (n : ℕ) {δ : ℝ} (hδ : δ < (n : ℝ)⁻¹) :
    (n + 1) / 2 ≤ regularityCodim (homogDegOne n) δ ∧
      (n : ℝ) / 2 ≤ regularityCodim (homogDegOne n) δ := by
  classical
  have h1 : (n + 1) / 2 ≤ regularityCodim (homogDegOne n) δ := by
    rw [le_regularityCodim_iff]
    intro U hUne hreg
    by_contra hlt
    rw [Fintype.card_fin] at hlt
    have hcodim : 2 * (n - finrank Bool U.direction) < n := by omega
    obtain ⟨W, hW⟩ := exists_isCompl_bool (orthogonal U.direction)
    obtain ⟨γ, hγW, hγ0, hwt1⟩ := obs25_nonzero_weightOne hW.symm hcodim
    obtain ⟨α, hα⟩ := hUne
    have hUeq : AffineSubspace.mk' α U.direction = U := AffineSubspace.mk'_eq hα
    have hreg' := (isSubspaceRegular_iff_forall_mem_compl hW.symm).mp (hUeq ▸ hreg) γ hγW hγ0
    rw [subspaceFourierCoeff_eq_sum_coset] at hreg'
    obtain ⟨v₀, hv₀⟩ := Finset.card_eq_one.mp hwt1
    have hv₀_mem : v₀ ∈ Finset.univ.filter
        (fun v : BitString n => weight v = 1 ∧ γ + v ∈ orthogonal U.direction) := by
      rw [hv₀]; exact Finset.mem_singleton_self v₀
    rw [Finset.mem_filter] at hv₀_mem
    have hβ₀_mem : γ + v₀ ∈ submoduleFinset (orthogonal U.direction) :=
      mem_submoduleFinset.mpr hv₀_mem.2.2
    have hsum : ∑ β ∈ submoduleFinset (orthogonal U.direction),
        vecFourierCoeff (homogDegOne n) (γ + β) * vecChi (γ + β) α =
        (n : ℝ)⁻¹ * vecChi v₀ α := by
      rw [Finset.sum_eq_single (γ + v₀)]
      · have hadd : γ + (γ + v₀) = v₀ := by rw [← add_assoc, BitString.add_self, zero_add]
        rw [hadd, vecFourierCoeff_homogDegOne]
        simp [hv₀_mem.2.1]
      · intro β hβ hne
        rw [vecFourierCoeff_homogDegOne]
        split_ifs with hw
        · exfalso
          rw [mem_submoduleFinset] at hβ
          have hv_mem : γ + β ∈ Finset.univ.filter
              (fun v : BitString n => weight v = 1 ∧ γ + v ∈ orthogonal U.direction) := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, ?_⟩
            rwa [← add_assoc, BitString.add_self, zero_add]
          rw [hv₀, Finset.mem_singleton] at hv_mem
          apply hne
          calc
            β = γ + (γ + β) := by rw [← add_assoc, BitString.add_self, zero_add]
            _ = γ + v₀ := by rw [hv_mem]
        · simp
      · intro hnot; exact absurd hβ₀_mem hnot
    rw [hsum, abs_mul, abs_vecChi, mul_one, abs_inv, abs_of_nonneg (Nat.cast_nonneg n)] at hreg'
    linarith
  refine ⟨h1, ?_⟩
  have h2 : (n : ℝ) / 2 ≤ ((n + 1) / 2 : ℕ) := by
    have : n ≤ 2 * ((n + 1) / 2) := by omega
    have hreal : (n : ℝ) ≤ 2 * (((n + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  exact h2.trans (by exact_mod_cast h1)

end DegreeOneLower

/-! ### Lemma 27: Degree-d Bounded Lower Bound -/

section DegreeDBounds

private theorem prod_range_sub_eq_factorial (d : ℕ) :
    ∏ j ∈ Finset.range d, (d - j) = Nat.factorial d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.prod_range_succ', Nat.sub_zero, Nat.factorial_succ, mul_comm, ← ih]
    congr 1
    exact Finset.prod_congr rfl fun j _ => by omega

private theorem prod_range_sub_eq_descFactorial (k d : ℕ) :
    ∏ j ∈ Finset.range d, (k - j) = k.descFactorial d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.prod_range_succ, Nat.descFactorial_succ, ih, mul_comm]

private theorem rpow_div_choose_le {k d : ℕ} (hd : 1 ≤ d) (hk : d ≤ k) :
    ((k : ℝ) / d) ^ d ≤ (k.choose d : ℝ) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hfac_pos : (0 : ℝ) < Nat.factorial d := Nat.cast_pos.mpr (Nat.factorial_pos d)
  have hdesc : (k.choose d : ℝ) * (Nat.factorial d : ℝ) = (k.descFactorial d : ℝ) := by
    exact_mod_cast (mul_comm (k.choose d) (Nat.factorial d)).trans
      (Nat.descFactorial_eq_factorial_mul_choose k d).symm
  have hprod_nat : k ^ d * Nat.factorial d ≤ d ^ d * k.descFactorial d := by
    have hL : k ^ d * Nat.factorial d = ∏ j ∈ Finset.range d, (k * (d - j)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
        ← prod_range_sub_eq_factorial d]
    have hR : d ^ d * k.descFactorial d = ∏ j ∈ Finset.range d, (d * (k - j)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
        ← prod_range_sub_eq_descFactorial k d]
    rw [hL, hR]
    refine Finset.prod_le_prod fun j _ => ?_
    rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, mul_comm d k]
    exact Nat.sub_le_sub_left (Nat.mul_le_mul_right j hk) _
  have hprod_le : (k : ℝ) ^ d * (Nat.factorial d : ℝ) ≤
      (d : ℝ) ^ d * (k.descFactorial d : ℝ) := by
    exact_mod_cast hprod_nat
  rw [div_pow, div_le_iff₀ (pow_pos hd_pos d)]
  have hmul : (k : ℝ) ^ d * (Nat.factorial d : ℝ) ≤
      (k.choose d : ℝ) * (d : ℝ) ^ d * (Nat.factorial d : ℝ) := by
    calc
      (k : ℝ) ^ d * (Nat.factorial d : ℝ) ≤ (d : ℝ) ^ d * (k.descFactorial d : ℝ) := hprod_le
      _ = (d : ℝ) ^ d * ((k.choose d : ℝ) * (Nat.factorial d : ℝ)) := by rw [hdesc]
      _ = (k.choose d : ℝ) * (d : ℝ) ^ d * (Nat.factorial d : ℝ) := by ring
  exact le_of_mul_le_mul_right hmul hfac_pos

private theorem two_pow_sub_one_ge_four_div_three_mul {d : ℕ} (hd : 3 ≤ d) :
    4 * (d : ℝ) / 3 ≤ (2 : ℝ) ^ (d - 1) := by
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hm_ge3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
    rw [show m + 1 - 1 = (m - 1) + 1 by omega, pow_succ, Nat.cast_add, Nat.cast_one]
    linarith

private theorem lemma27_choose_bound {n d k' : ℕ} (hd : 3 ≤ d) (hn : 1 ≤ n)
    (hk' : (2 : ℝ) * d * (n : ℝ) ^ (1 / ((d : ℝ) - 1)) ≤ k') (_hkn : k' ≤ n) :
    n * (k' + 1) + n ≤ k'.choose d := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hrpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / ((d : ℝ) - 1)) :=
    Real.one_le_rpow hn_ge1 (div_nonneg zero_le_one (by linarith))
  have hk'_ge_2d : 2 * d ≤ k' := by
    have : (2 : ℝ) * d ≤ k' := le_trans (by nlinarith) hk'
    exact_mod_cast this
  have hk'_ge_6 : 6 ≤ k' := by omega
  have hk'_real : (6 : ℝ) ≤ k' := by exact_mod_cast hk'_ge_6
  have h1 : ((k' : ℝ) / d) ^ d ≤ (k'.choose d : ℝ) :=
    rpow_div_choose_le (by omega) (by omega)
  have hpow_split : ((k' : ℝ) / d) ^ d = ((k' : ℝ) / d) * ((k' : ℝ) / d) ^ (d - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hbase : 2 * (n : ℝ) ^ (1 / ((d : ℝ) - 1)) ≤ (k' : ℝ) / d := by
    rw [le_div_iff₀ hd_pos]
    linarith
  have hpow_ge : (2 : ℝ) ^ (d - 1) * (n : ℝ) ≤ ((k' : ℝ) / d) ^ (d - 1) := by
    have hrpow_eq : ((n : ℝ) ^ (1 / ((d : ℝ) - 1))) ^ (d - 1) = (n : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n), Nat.cast_sub (by omega),
        Nat.cast_one]
      have hd1 : (d : ℝ) - 1 ≠ 0 := by linarith
      rw [one_div_mul_cancel hd1, Real.rpow_one]
    calc
      (2 : ℝ) ^ (d - 1) * (n : ℝ)
        = (2 * (n : ℝ) ^ (1 / ((d : ℝ) - 1))) ^ (d - 1) := by
          rw [mul_pow, hrpow_eq]
      _ ≤ ((k' : ℝ) / d) ^ (d - 1) :=
          pow_le_pow_left₀ (by positivity) hbase (d - 1)
  have h43 : (4 * (d : ℝ) / 3) * (n : ℝ) ≤ ((k' : ℝ) / d) ^ (d - 1) := by
    calc
      (4 * (d : ℝ) / 3) * (n : ℝ) ≤ (2 : ℝ) ^ (d - 1) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right (two_pow_sub_one_ge_four_div_three_mul hd) (Nat.cast_nonneg n)
      _ ≤ ((k' : ℝ) / d) ^ (d - 1) := hpow_ge
  have hfinal : ((k' : ℝ) + 2) * (n : ℝ) ≤ (k'.choose d : ℝ) := by
    calc
      ((k' : ℝ) + 2) * (n : ℝ)
        ≤ (4 / 3 : ℝ) * (k' : ℝ) * (n : ℝ) := by nlinarith
      _ = ((k' : ℝ) / d) * ((4 * (d : ℝ) / 3) * (n : ℝ)) := by
          field_simp
      _ ≤ ((k' : ℝ) / d) * ((k' : ℝ) / d) ^ (d - 1) :=
          mul_le_mul_of_nonneg_left h43 (by positivity)
      _ = ((k' : ℝ) / d) ^ d := hpow_split.symm
      _ ≤ (k'.choose d : ℝ) := h1
  have hfinal_nat : n * (k' + 1) + n ≤ k'.choose d := by
    have : ((n * (k' + 1) + n : ℕ) : ℝ) ≤ (k'.choose d : ℝ) := by
      push_cast
      linarith
    exact_mod_cast this
  exact hfinal_nat

/-- The finset of weight-`d` vectors in `BitString n`. -/
@[expose] def weightFinset (n d : ℕ) : Finset (BitString n) :=
  Finset.univ.filter fun γ => weight γ = d

@[simp]
theorem mem_weightFinset {n d : ℕ} {γ : BitString n} :
    γ ∈ weightFinset n d ↔ weight γ = d := by
  simp [weightFinset]

theorem card_weightFinset_inter_coordSubspace (n d : ℕ) (J : Finset (Fin n)) :
    #(@Finset.filter (BitString n) (· ∈ coordSubspace J)
        (fun x => Classical.propDecidable (x ∈ coordSubspace J)) (weightFinset n d)) =
      (#J).choose d := by
  classical
  have hbij : #((weightFinset n d).filter (· ∈ coordSubspace J)) = #(J.powersetCard d) := by
    refine Finset.card_bij (fun γ _ => vecSupport γ) ?_ ?_ ?_
    · intro γ hγ
      rw [Finset.mem_filter, mem_weightFinset, mem_coordSubspace_iff_vecSupport_subset] at hγ
      exact Finset.mem_powersetCard.mpr ⟨hγ.2, by rw [card_vecSupport, hγ.1]⟩
    · intro γ₁ _ γ₂ _ h
      rw [← ofFinset_vecSupport γ₁, ← ofFinset_vecSupport γ₂, h]
    · intro S hS
      rw [Finset.mem_powersetCard] at hS
      refine ⟨ofFinset S, Finset.mem_filter.mpr ⟨mem_weightFinset.mpr ?_,
        mem_coordSubspace_iff_vecSupport_subset.mpr ?_⟩, vecSupport_ofFinset S⟩
      · rw [← card_vecSupport, vecSupport_ofFinset, hS.2]
      · rw [vecSupport_ofFinset]; exact hS.1
  rw [hbij, Finset.card_powersetCard]

theorem card_weightFinset (n d : ℕ) : #(weightFinset n d) = n.choose d := by
  classical
  have h : weightFinset n d = (weightFinset n d).filter (· ∈ coordSubspace Finset.univ) := by
    ext γ
    simp
  rw [h, card_weightFinset_inter_coordSubspace, Finset.card_univ, Fintype.card_fin]

/-- Homogeneous degree-`d` function signed by `z : ↥(weightFinset n d) → Bool`. -/
@[expose] noncomputable def randHomogDeg (n d : ℕ) (z : ↥(weightFinset n d) → Bool)
    (x : BitString n) : ℝ :=
  (n.choose d : ℝ)⁻¹ * ∑ γ : ↥(weightFinset n d), signVal (z γ) * vecChi γ.1 x

theorem abs_randHomogDeg_le_one (n d : ℕ) (z : ↥(weightFinset n d) → Bool) (x : BitString n) :
    |randHomogDeg n d z x| ≤ 1 := by
  rw [randHomogDeg]
  by_cases hch : n.choose d = 0
  · simp [hch]
  · have hpos : (0 : ℝ) < n.choose d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hch)
    rw [abs_mul, abs_inv, abs_of_nonneg hpos.le, inv_mul_le_iff₀ hpos, mul_one]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h1 : ∀ γ ∈ (Finset.univ : Finset ↥(weightFinset n d)),
        |signVal (z γ) * vecChi γ.1 x| = 1 := fun γ _ => by
      rw [abs_mul, abs_signVal, abs_vecChi, mul_one]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      card_weightFinset, nsmul_eq_mul, mul_one]

theorem vecFourierCoeff_randHomogDeg (n d : ℕ) (z : ↥(weightFinset n d) → Bool)
    (β : BitString n) :
    vecFourierCoeff (randHomogDeg n d z) β =
      if h : β ∈ weightFinset n d then (n.choose d : ℝ)⁻¹ * signVal (z ⟨β, h⟩) else 0 := by
  classical
  rw [vecFourierCoeff_eq_expect]
  have hf_eq : randHomogDeg n d z = fun x =>
      ∑ γ : ↥(weightFinset n d), ((n.choose d : ℝ)⁻¹ * signVal (z γ)) * vecChi γ.1 x :=
    funext fun x => by
      rw [randHomogDeg, Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ _ => by ring
  simp_rw [hf_eq, Finset.sum_mul, Finset.expect_sum_comm]
  have hterm : ∀ γ : ↥(weightFinset n d),
      (𝔼 x : BitString n, ((n.choose d : ℝ)⁻¹ * signVal (z γ)) * vecChi γ.1 x * vecChi β x) =
        ((n.choose d : ℝ)⁻¹ * signVal (z γ)) * if γ.1 = β then 1 else 0 := fun γ => by
    have hmul : (fun x : BitString n =>
        ((n.choose d : ℝ)⁻¹ * signVal (z γ)) * vecChi γ.1 x * vecChi β x) =
        fun x => ((n.choose d : ℝ)⁻¹ * signVal (z γ)) * (vecChi γ.1 x * vecChi β x) :=
      funext fun x => by ring
    rw [hmul, ← Finset.mul_expect]
    have hc := vecFourierCoeff_vecChi γ.1 β
    rw [vecFourierCoeff_eq_expect] at hc
    rw [hc]
  simp_rw [hterm]
  by_cases hβ : β ∈ weightFinset n d
  · rw [dite_eq_left_of_eq_true (eq_true hβ), Finset.sum_eq_single ⟨β, hβ⟩]
    · simp
    · intro γ _ hne
      have hne' : γ.1 ≠ β := fun h => hne (Subtype.ext h)
      simp [hne']
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · rw [dite_eq_right_of_eq_false (eq_false hβ)]
    refine Finset.sum_eq_zero fun γ _ => ?_
    have hne : γ.1 ≠ β := fun h => hβ (h ▸ γ.2)
    simp [hne]

theorem totalDegree_randHomogDeg_le (n d : ℕ) (z : ↥(weightFinset n d) → Bool) :
    totalDegree (randHomogDeg n d z) ≤ d := by
  rw [totalDegree_le_iff_vecFourierCoeff_eq_zero]
  intro β hβ
  rw [vecFourierCoeff_randHomogDeg]
  split_ifs with hmem
  · rw [mem_weightFinset] at hmem; omega
  · rfl

private theorem card_bad_sign_on_subspace_le {n d k' : ℕ} (_hd : 1 ≤ d) {δ : ℝ}
    (hδ : δ < (n.choose d : ℝ)⁻¹) (V : Submodule Bool (BitString n)) (α : BitString n)
    (hdim : finrank Bool V = k') :
    #(@Finset.filter (↥(weightFinset n d) → Bool)
        (fun z => IsSubspaceRegular (randHomogDeg n d z) (AffineSubspace.mk' α V) δ)
        (fun _ => Classical.propDecidable _) Finset.univ) ≤
      2 ^ (n.choose d - k'.choose d) := by
  classical
  obtain ⟨J, hJ_compl, hJ_card⟩ := exists_subset_isCompl_coordSubspace n (orthogonal V)
  have hJk : #J = k' := by
    have h1 := finrank_orthogonal_add_finrank_bool V
    rw [Fintype.card_fin, hdim] at h1
    have hO : finrank Bool (orthogonal V) = n - k' := Nat.eq_sub_of_add_eq h1
    have hk_le : k' ≤ n := Nat.le.intro (add_comm k' _ ▸ h1)
    rw [hJ_card, hO, Nat.sub_sub_self hk_le]
  let B := (weightFinset n d).filter (· ∈ coordSubspace J)
  let Rest := (weightFinset n d) \ B
  have hB_card : #B = k'.choose d := by
    rw [← hJk]
    exact card_weightFinset_inter_coordSubspace n d J
  have hRest_card : #Rest = n.choose d - k'.choose d := by
    rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), card_weightFinset, hB_card]
  by_cases hnd : n.choose d = 0
  · rw [hnd, Nat.zero_sub, pow_zero]
    refine (Finset.card_le_univ _).trans_eq ?_
    rw [Fintype.card_fun, Fintype.card_coe, card_weightFinset, hnd, Fintype.card_bool, pow_zero]
  · have hn_pos : (0 : ℝ) < n.choose d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hnd)
    have hreg_det : ∀ z₁ z₂ : ↥(weightFinset n d) → Bool,
        IsSubspaceRegular (randHomogDeg n d z₁) (AffineSubspace.mk' α V) δ →
        IsSubspaceRegular (randHomogDeg n d z₂) (AffineSubspace.mk' α V) δ →
        (∀ γ : ↥Rest, z₁ ⟨γ.1, (Finset.mem_sdiff.mp γ.2).1⟩ =
          z₂ ⟨γ.1, (Finset.mem_sdiff.mp γ.2).1⟩) →
        z₁ = z₂ := by
      intro z₁ z₂ hz₁ hz₂ hrest
      funext γ
      by_cases hγB : γ.1 ∈ B
      · have hγJ : γ.1 ∈ coordSubspace J := (Finset.mem_filter.mp hγB).2
        have hγ_ne : γ.1 ≠ 0 := fun h0 => by
          have hw := mem_weightFinset.mp γ.2
          rw [h0, ← card_vecSupport, vecSupport_zero, Finset.card_empty] at hw
          omega
        have hγ_notin : γ.1 ∉ orthogonal V := fun hmem => by
          have hbot : γ.1 ∈ coordSubspace J ⊓ orthogonal V := ⟨hγJ, hmem⟩
          rw [hJ_compl.disjoint.eq_bot, Submodule.mem_bot] at hbot
          exact hγ_ne hbot
        have hcoeff_eq : ∀ z : ↥(weightFinset n d) → Bool,
            IsSubspaceRegular (randHomogDeg n d z) (AffineSubspace.mk' α V) δ →
            vecFourierCoeff (randHomogDeg n d z) γ.1 * vecChi γ.1 α =
              -(∑ β ∈ (submoduleFinset (orthogonal V)).erase 0,
                vecFourierCoeff (randHomogDeg n d z) (γ.1 + β) * vecChi (γ.1 + β) α) := by
          intro z hz
          have hsub := hz γ.1 (by simpa [AffineSubspace.direction_mk'] using hγ_notin) α
            (AffineSubspace.self_mem_mk' α V)
          rw [AffineSubspace.direction_mk', subspaceFourierCoeff_eq_sum_coset] at hsub
          let intTerm : BitString n → ℤ := fun β =>
            if hmem : γ.1 + β ∈ weightFinset n d then
              (if z ⟨γ.1 + β, hmem⟩ then (-1 : ℤ) else 1) *
                (if (γ.1 + β) ⬝ᵥ α then (-1 : ℤ) else 1)
            else 0
          have hsum_int :
              ∑ β ∈ submoduleFinset (orthogonal V),
                vecFourierCoeff (randHomogDeg n d z) (γ.1 + β) * vecChi (γ.1 + β) α =
                (n.choose d : ℝ)⁻¹ * ∑ β ∈ submoduleFinset (orthogonal V), (intTerm β : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun β _ => ?_
            rw [vecFourierCoeff_randHomogDeg, vecChi_eq_signVal]
            dsimp only [intTerm]
            by_cases hmem : γ.1 + β ∈ weightFinset n d
            · rw [dite_eq_left_of_eq_true (eq_true hmem), dite_eq_left_of_eq_true (eq_true hmem)]
              cases hz_b : z ⟨γ.1 + β, hmem⟩ <;> cases hdot : (γ.1 + β) ⬝ᵥ α <;>
                simp [signVal]
            · simp [hmem]
          let Z : ℤ := ∑ β ∈ submoduleFinset (orthogonal V), intTerm β
          have hZ_lt : |(Z : ℝ)| < 1 := by
            have h1 : |(n.choose d : ℝ)⁻¹ * (Z : ℝ)| ≤ δ := by
              simpa [Z, hsum_int, Int.cast_sum] using hsub
            rw [abs_mul, abs_inv, abs_of_nonneg hn_pos.le, inv_mul_le_iff₀ hn_pos] at h1
            have hlt : δ * (n.choose d : ℝ) < 1 := by
              rwa [inv_eq_one_div, lt_div_iff₀ hn_pos] at hδ
            linarith
          have hZ0 : Z = 0 := by
            by_contra hne
            have h1 : (1 : ℝ) ≤ |(Z : ℝ)| := by exact_mod_cast Int.one_le_abs hne
            linarith
          have h0_sum : ∑ β ∈ submoduleFinset (orthogonal V),
              vecFourierCoeff (randHomogDeg n d z) (γ.1 + β) * vecChi (γ.1 + β) α = 0 := by
            rw [hsum_int]
            have : ∑ β ∈ submoduleFinset (orthogonal V), (intTerm β : ℝ) = (Z : ℝ) := by
              simp [Z]
            rw [this, hZ0, Int.cast_zero, mul_zero]
          have h0_mem : (0 : BitString n) ∈ submoduleFinset (orthogonal V) :=
            mem_submoduleFinset.mpr (orthogonal V).zero_mem
          rw [← Finset.add_sum_erase _ _ h0_mem, add_zero] at h0_sum
          linarith
        have hrest_sum :
            ∑ β ∈ (submoduleFinset (orthogonal V)).erase 0,
              vecFourierCoeff (randHomogDeg n d z₁) (γ.1 + β) * vecChi (γ.1 + β) α =
            ∑ β ∈ (submoduleFinset (orthogonal V)).erase 0,
              vecFourierCoeff (randHomogDeg n d z₂) (γ.1 + β) * vecChi (γ.1 + β) α := by
          refine Finset.sum_congr rfl fun β hβ => ?_
          rw [Finset.mem_erase, mem_submoduleFinset] at hβ
          rw [vecFourierCoeff_randHomogDeg, vecFourierCoeff_randHomogDeg]
          split_ifs with hmem
          · have hnotinB : γ.1 + β ∉ B := fun hmemB => by
              have hJ : γ.1 + β ∈ coordSubspace J := (Finset.mem_filter.mp hmemB).2
              have hβJ : β ∈ coordSubspace J := by
                have heq : β = (γ.1 + β) + γ.1 := by
                  calc
                    β = 0 + β := (zero_add β).symm
                    _ = (γ.1 + γ.1) + β := by rw [BitString.add_self]
                    _ = (γ.1 + β) + γ.1 := by abel
                exact heq ▸ (coordSubspace J).add_mem hJ hγJ
              have hbot : β ∈ coordSubspace J ⊓ orthogonal V := ⟨hβJ, hβ.2⟩
              rw [hJ_compl.disjoint.eq_bot, Submodule.mem_bot] at hbot
              exact hβ.1 hbot
            have hR : γ.1 + β ∈ Rest := Finset.mem_sdiff.mpr ⟨hmem, hnotinB⟩
            have hz_eq := hrest ⟨γ.1 + β, hR⟩
            dsimp only at hz_eq
            rw [hz_eq]
          · rfl
        have hterm_eq :
            vecFourierCoeff (randHomogDeg n d z₁) γ.1 * vecChi γ.1 α =
              vecFourierCoeff (randHomogDeg n d z₂) γ.1 * vecChi γ.1 α := by
          rw [hcoeff_eq z₁ hz₁, hcoeff_eq z₂ hz₂, hrest_sum]
        simp only [vecFourierCoeff_randHomogDeg, γ.2, ↓reduceDIte] at hterm_eq
        have hchi_ne : vecChi γ.1 α ≠ 0 := by
          intro h0
          have := abs_vecChi γ.1 α
          rw [h0, abs_zero] at this
          norm_num at this
        have hinv_ne : (n.choose d : ℝ)⁻¹ ≠ 0 := inv_ne_zero hn_pos.ne'
        have hsign : signVal (z₁ γ) = signVal (z₂ γ) :=
          mul_left_cancel₀ hinv_ne (mul_right_cancel₀ hchi_ne (by simpa [mul_assoc] using hterm_eq))
        cases h1 : z₁ γ <;> cases h2 : z₂ γ
        · rfl
        · exfalso; simp [h1, h2, signVal] at hsign; norm_num at hsign
        · exfalso; simp [h1, h2, signVal] at hsign; norm_num at hsign
        · rfl
      · have hR : γ.1 ∈ Rest := Finset.mem_sdiff.mpr ⟨γ.2, hγB⟩
        exact hrest ⟨γ.1, hR⟩
    let bad := Finset.univ.filter fun z : ↥(weightFinset n d) → Bool =>
      IsSubspaceRegular (randHomogDeg n d z) (AffineSubspace.mk' α V) δ
    let restrict : (↥(weightFinset n d) → Bool) → (↥Rest → Bool) :=
      fun z γ => z ⟨γ.1, (Finset.mem_sdiff.mp γ.2).1⟩
    have hinj : Set.InjOn restrict bad := fun z₁ hz₁ z₂ hz₂ h => by
      rw [Finset.coe_filter] at hz₁ hz₂
      exact hreg_det z₁ z₂ hz₁.2 hz₂.2 (fun γ => congrFun h γ)
    have hcard := Finset.card_le_card_of_injOn restrict (fun _ _ => Finset.mem_univ _) hinj
    refine hcard.trans_eq ?_
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_bool, hRest_card]

theorem exists_fin_generators {n k' : ℕ} (V : Submodule Bool (BitString n))
    (hdim : finrank Bool V = k') :
    ∃ vs : Fin k' → BitString n, Submodule.span Bool (Set.range vs) = V := by
  let VZ := submoduleZModIso (Fin n) V
  have hdimZ : finrank (ZMod 2) VZ = k' := by simpa [VZ] using hdim
  let eZ : (Fin k' → ZMod 2) ≃ₗ[ZMod 2] VZ :=
    LinearEquiv.ofFinrankEq (Fin k' → ZMod 2) VZ (by simp [hdimZ])
  let vs : Fin k' → BitString n := fun i =>
    (toZModSpace (Fin n)).symm (eZ (Pi.single i 1)).1
  refine ⟨vs, le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    change (toZModSpace (Fin n)).symm (eZ (Pi.single i 1)).1 ∈ V
    rw [← toZModSpace_mem_submoduleZModIso, LinearEquiv.apply_symm_apply]
    exact (eZ (Pi.single i 1)).2
  · intro x hx
    let xZ : VZ := ⟨toZModSpace (Fin n) x, toZModSpace_mem_submoduleZModIso.mpr hx⟩
    let c : Fin k' → ZMod 2 := eZ.symm xZ
    have hc : eZ c = xZ := eZ.apply_symm_apply xZ
    have hsumZ : (toZModSpace (Fin n) x) = ∑ i : Fin k', c i • (eZ (Pi.single i 1)).1 := by
      have hc_sum : c = ∑ i : Fin k', c i • Pi.single i (1 : ZMod 2) := by
        funext j
        rw [Finset.sum_apply, Finset.sum_eq_single j]
        · simp
        · intro i _ hij; simp [Pi.single_eq_of_ne hij.symm]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      calc
        toZModSpace (Fin n) x = (eZ c).1 := congrArg Subtype.val hc.symm
        _ = (eZ (∑ i : Fin k', c i • Pi.single i (1 : ZMod 2))).1 := by rw [← hc_sum]
        _ = ∑ i : Fin k', c i • (eZ (Pi.single i 1)).1 := by
          simp [map_sum, map_smul]
    have hx_eq : x = ∑ i : Fin k', (c i != 0) • vs i := by
      apply (toZModSpace (Fin n)).injective
      rw [hsumZ, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [vs]
      have hc01 : c i = 0 ∨ c i = 1 := by
        generalize c i = a
        fin_cases a
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases hc01 with h0 | h1
      · simp [h0]
        rfl
      · have hbne : ((1 : ZMod 2) != 0) = true := by decide
        have hone : (true : Bool) • vs i = vs i := funext fun j => by
          change true * vs i j = vs i j
          cases vs i j <;> rfl
        dsimp only [vs] at hone
        rw [h1, hbne, hone, LinearEquiv.apply_symm_apply, _root_.one_smul]
    rw [hx_eq]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- **Lemma 27**: For `d ≥ 3` and `δ < C(n, d)⁻¹`, there exists a degree-`d` bounded function
`f : 𝔽₂ⁿ → [-1, 1]` with `r(f, δ) ≥ n - 2 d n^{1 / (d - 1)}`. -/
theorem lemma27_degree_d_lower {d n : ℕ} (hd : 3 ≤ d) {δ : ℝ} (hδ : δ < (n.choose d : ℝ)⁻¹) :
    ∃ f : BitString n → ℝ, totalDegree f ≤ d ∧ (∀ x, |f x| ≤ 1) ∧
      (n : ℝ) - 2 * (d : ℝ) * ((n : ℝ) ^ (1 / ((d : ℝ) - 1)) : ℝ) ≤
        (regularityCodim f δ : ℝ) := by
  classical
  let k₀ : ℕ := Nat.ceil ((2 : ℝ) * (d : ℝ) * ((n : ℝ) ^ (1 / ((d : ℝ) - 1)) : ℝ))
  have hk₀_def : k₀ = Nat.ceil ((2 : ℝ) * (d : ℝ) * ((n : ℝ) ^ (1 / ((d : ℝ) - 1)) : ℝ)) := rfl
  by_cases hn_lt : n < k₀
  · refine ⟨0, ?_, fun _ => by simp, ?_⟩
    · rw [totalDegree_le_iff_fourierCoeff_eq_zero]
      intro S _
      simp [fourierCoeff]
    · have hk₀_real : (n : ℝ) < 2 * (d : ℝ) * ((n : ℝ) ^ (1 / ((d : ℝ) - 1)) : ℝ) :=
        Nat.lt_ceil.mp (hk₀_def ▸ hn_lt)
      have hreg_nn : (0 : ℝ) ≤ (regularityCodim (0 : BitString n → ℝ) δ : ℝ) := Nat.cast_nonneg _
      linarith
  · have hk₀_le_n : k₀ ≤ n := Nat.le_of_not_lt hn_lt
    by_cases hn0 : n = 0
    · subst hn0
      refine ⟨0, ?_, fun _ => by simp, ?_⟩
      · rw [totalDegree_le_iff_fourierCoeff_eq_zero]; intro S _; simp [fourierCoeff]
      · have h0 : ((0 : ℝ) ^ (1 / ((d : ℝ) - 1)) : ℝ) = 0 := Real.zero_rpow (by
          have : (3 : ℝ) ≤ d := by exact_mod_cast hd
          exact one_div_ne_zero (by linarith))
        rw [Nat.cast_zero, h0, mul_zero, sub_zero]
        exact Nat.cast_nonneg _
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
      have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
      have hk₀_pos : 1 ≤ k₀ := by
        have hr1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / ((d : ℝ) - 1)) :=
          Real.one_le_rpow (by exact_mod_cast hn1) (div_nonneg zero_le_one (by linarith))
        have h6 : (6 : ℝ) ≤ 2 * (d : ℝ) * (n : ℝ) ^ (1 / ((d : ℝ) - 1)) := by nlinarith
        have hceil : (2 : ℝ) * (d : ℝ) * (n : ℝ) ^ (1 / ((d : ℝ) - 1)) ≤ k₀ := by
          rw [hk₀_def]; exact Nat.le_ceil _
        have hk0_ge : (1 : ℝ) ≤ (k₀ : ℝ) := by linarith
        exact_mod_cast hk0_ge
      let badForK : ℕ → Finset (↥(weightFinset n d) → Bool) := fun k' =>
        ((Finset.univ : Finset ((Fin k' → BitString n) × BitString n)).filter
          fun p => finrank Bool (Submodule.span Bool (Set.range p.1)) = k').biUnion fun p =>
          Finset.univ.filter fun z =>
            IsSubspaceRegular (randHomogDeg n d z)
              (AffineSubspace.mk' p.2 (Submodule.span Bool (Set.range p.1))) δ
      let allBad : Finset (↥(weightFinset n d) → Bool) :=
        (Finset.Icc k₀ n).biUnion badForK
      have hbadForK_card : ∀ k' ∈ Finset.Icc k₀ n, #(badForK k') ≤ 2 ^ (n.choose d - n) := by
        intro k' hk'
        rw [Finset.mem_Icc] at hk'
        have hk₀_real : (2 : ℝ) * (d : ℝ) * (n : ℝ) ^ (1 / ((d : ℝ) - 1)) ≤ k₀ := by
          rw [hk₀_def]; exact Nat.le_ceil _
        have hk'_real : (2 : ℝ) * (d : ℝ) * (n : ℝ) ^ (1 / ((d : ℝ) - 1)) ≤ k' :=
          hk₀_real.trans (by exact_mod_cast hk'.1)
        have hch := lemma27_choose_bound hd hn1 hk'_real hk'.2
        have hch_le : k'.choose d ≤ n.choose d := Nat.choose_le_choose d hk'.2
        refine (Finset.card_biUnion_le).trans ?_
        have hterm : ∀ p ∈ (Finset.univ : Finset ((Fin k' → BitString n) × BitString n)).filter
            (fun p => finrank Bool (Submodule.span Bool (Set.range p.1)) = k'),
            #(Finset.univ.filter fun z : ↥(weightFinset n d) → Bool =>
              IsSubspaceRegular (randHomogDeg n d z)
                (AffineSubspace.mk' p.2 (Submodule.span Bool (Set.range p.1))) δ) ≤
              2 ^ (n.choose d - k'.choose d) := fun p hp => by
          rw [Finset.mem_filter] at hp
          exact card_bad_sign_on_subspace_le (by omega) hδ _ p.2 hp.2
        refine (Finset.sum_le_sum hterm).trans ?_
        rw [Finset.sum_const, smul_eq_mul]
        have hfilter_card :
            #((Finset.univ : Finset ((Fin k' → BitString n) × BitString n)).filter
              fun p => finrank Bool (Submodule.span Bool (Set.range p.1)) = k') ≤
              2 ^ (n * (k' + 1)) := by
          refine (Finset.card_filter_le _ _).trans_eq ?_
          rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
            Fintype.card_fin, Fintype.card_fin, Fintype.card_bool, ← pow_mul, ← pow_add]
          congr 1
        calc
          _ ≤ 2 ^ (n * (k' + 1)) * 2 ^ (n.choose d - k'.choose d) :=
              Nat.mul_le_mul_right _ hfilter_card
          _ = 2 ^ (n * (k' + 1) + (n.choose d - k'.choose d)) := (pow_add 2 _ _).symm
          _ ≤ 2 ^ (n.choose d - n) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hallBad_lt : #allBad < 2 ^ (n.choose d) := by
        have hsum := Finset.card_biUnion_le (s := Finset.Icc k₀ n) (t := badForK)
        have hle1 : #allBad ≤ #(Finset.Icc k₀ n) * 2 ^ (n.choose d - n) :=
          hsum.trans ((Finset.sum_le_sum fun k' hk' => hbadForK_card k' hk').trans_eq
            (by rw [Finset.sum_const, smul_eq_mul]))
        have hIcc_lt : #(Finset.Icc k₀ n) < 2 ^ n := by
          rw [Nat.card_Icc]
          exact (by omega : n + 1 - k₀ ≤ n).trans_lt Nat.lt_two_pow_self
        have hn_le_ch : n ≤ n.choose d := by
          have hk₀_real : (2 : ℝ) * (d : ℝ) * (n : ℝ) ^ (1 / ((d : ℝ) - 1)) ≤ k₀ := by
            rw [hk₀_def]; exact Nat.le_ceil _
          have hch := lemma27_choose_bound hd hn1 hk₀_real hk₀_le_n
          exact (by omega : n ≤ k₀.choose d).trans (Nat.choose_le_choose d hk₀_le_n)
        calc
          #allBad ≤ #(Finset.Icc k₀ n) * 2 ^ (n.choose d - n) := hle1
          _ < 2 ^ n * 2 ^ (n.choose d - n) := Nat.mul_lt_mul_of_pos_right hIcc_lt (by positivity)
          _ = 2 ^ (n + (n.choose d - n)) := (pow_add 2 _ _).symm
          _ = 2 ^ (n.choose d) := by rw [Nat.add_sub_of_le hn_le_ch]
      have hcard_univ : #(Finset.univ : Finset (↥(weightFinset n d) →
        Bool)) = 2 ^ (n.choose d) := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, card_weightFinset,
          Fintype.card_bool]
      obtain ⟨z, -, hz_not⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (s := allBad) (t := Finset.univ) (hallBad_lt.trans_eq hcard_univ.symm)
      refine ⟨randHomogDeg n d z, totalDegree_randHomogDeg_le n d z,
        abs_randHomogDeg_le_one n d z, ?_⟩
      obtain ⟨U, hUne, hcodim, hreg⟩ :=
        exists_affineSubspace_regularityCodim (randHomogDeg n d z) δ
      have hdim_lt : finrank Bool U.direction < k₀ := by
        by_contra hge
        have hk₀_le_dim : k₀ ≤ finrank Bool U.direction := Nat.le_of_not_lt hge
        have hdim_le : finrank Bool U.direction ≤ n := by
          simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le U.direction
        obtain ⟨α, hα⟩ := hUne
        have hUeq : AffineSubspace.mk' α U.direction = U := AffineSubspace.mk'_eq hα
        obtain ⟨vs, hvs⟩ := exists_fin_generators U.direction rfl
        apply hz_not
        rw [Finset.mem_biUnion]
        refine ⟨finrank Bool U.direction, Finset.mem_Icc.mpr ⟨hk₀_le_dim, hdim_le⟩, ?_⟩
        rw [Finset.mem_biUnion]
        refine ⟨(vs, α), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvs.symm ▸ rfl⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        rwa [hvs, hUeq]
      have hdim_real :
          (finrank Bool U.direction : ℝ) <
            2 * (d : ℝ) * ((n : ℝ) ^ (1 / ((d : ℝ) - 1)) : ℝ) :=
        Nat.lt_ceil.mp (hk₀_def ▸ hdim_lt)
      have hcodim_eq : (regularityCodim (randHomogDeg n d z) δ : ℝ) =
          (n : ℝ) - finrank Bool U.direction := by
        have hle : finrank Bool U.direction ≤ n := by
          simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le U.direction
        rw [← hcodim, Fintype.card_fin, Nat.cast_sub hle]
      linarith

end DegreeDBounds

end Papers.lipics_icalp_2023_83
