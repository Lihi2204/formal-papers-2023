module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajaykrishnan E S, Soumen Maity, Abhishek
   Sahu, Saket Saurabh, "An Improved Exact Algorithm for Knot-Free Vertex Deletion",
   arXiv:2303.10866, https://arxiv.org/abs/2303.10866. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_10866.Algorithm
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Running-Time and Enumeration Upper Bounds (`arXiv:2303.10866`)

This module proves the headline upper bounds of Sections 5 and 7 of `arXiv:2303.10866`
(`main.tex`):

* `kfvdAlgo_mem_leaves_of_isMinimalKFVD`, `kfvdAlgo_correct`: exact optimality of `kfvdAlgo` and
  inclusion of every minimal KFVD in `(kfvdAlgo D).leaves`.
* `theorem3_algorithm_upper_bound` (`Theorem 3`): exact optimality plus explicit `O*(1.4549^n)`
  leaf, node, and computational work bounds for `kfvdAlgo`.
* `theorem5_minimal_kfvd_upper_bound` (`Theorem 5`): order-independent `1.4549^n` upper bound on
  the number of inclusion-wise minimal knot-free vertex deletion sets of any finite loopless
  digraph on `n` vertices.
-/

public section

namespace Papers.arxiv_2303_10866

variable {V : Type*}

/-- Every inclusion-wise minimal KFVD of `D` appears verbatim in `(kfvdAlgo D).leaves`. -/
theorem kfvdAlgo_mem_leaves_of_isMinimalKFVD [Fintype V] [LinearOrder V] {D : Digraph V}
    [Std.Irrefl D.Adj] [DecidableRel D.Adj] {S : Finset V} (hmin : IsMinimalKFVD D S) :
    S ∈ (kfvdAlgo D).leaves := by
  rw [kfvdAlgo_eq_kfvdBranch]
  have hpm : IsPlainMinimalWithSinksIn D Finset.univ Finset.univ S :=
    ⟨isMinimalKFVD_iff_isMinimalKFVDIn.mp hmin, fun _ _ ↦ Finset.mem_univ _⟩
  exact kfvdBranch_complete (Finset.Subset.refl _) hpm

/-- Exact correctness of `kfvdAlgo`: returns a valid KFVD `sol` of minimum cardinality `kfvdNum D`.
-/
theorem kfvdAlgo_correct [Fintype V] [LinearOrder V] (D : Digraph V) [Std.Irrefl D.Adj]
    [DecidableRel D.Adj] :
    IsKFVD D (kfvdAlgo D).sol ∧
      (kfvdAlgo D).val = (kfvdAlgo D).sol.card ∧
      (kfvdAlgo D).val = kfvdNum D := by
  have hsnd := kfvdBranch_sound D Finset.univ Finset.univ
  rw [← kfvdAlgo_eq_kfvdBranch] at hsnd
  have hkf : IsKFVD D (kfvdAlgo D).sol :=
    isKFVD_iff_isKFVDIn.mpr (hsnd.1 _ hsnd.2.1)
  have hval_eq : (kfvdAlgo D).val = (kfvdAlgo D).sol.card := hsnd.2.2.1
  refine ⟨hkf, hval_eq, le_antisymm ?_ ?_⟩
  · obtain ⟨S, hS, hcard⟩ := exists_isKFVD_card_eq_kfvdNum D
    have hmin : IsMinimalKFVD D S := ⟨hS, fun S' hss hS' ↦ by
      have hlt : S'.card < S.card := Finset.card_lt_card hss
      have hle : kfvdNum D ≤ S'.card := kfvdNum_le_card hS'
      omega⟩
    have hmem := kfvdAlgo_mem_leaves_of_isMinimalKFVD hmin
    exact (hsnd.2.2.2.1 S hmem).trans_eq hcard
  · rw [hval_eq]
    exact kfvdNum_le_card hkf

/-- `Theorem 3` (`thm:kfvd_upper`): `Algorithm 2` (`kfvdAlgo`) solves Knot-Free Vertex Deletion
exactly on every finite loopless digraph `D` on `n = Fintype.card V` vertices in `O*(1.4549^n)`
time, with explicit bounds:
* `(kfvdAlgo D).leaves.length ≤ 1.4549^n`,
* `(kfvdAlgo D).nodeCount ≤ (4 * n + 1) * 1.4549^n`, and
* `(kfvdAlgo D).workSteps ≤ ((n + 1)^4 + 1) * (4 * n + 1) * 1.4549^n`. -/
theorem theorem3_algorithm_upper_bound [Fintype V] [LinearOrder V] (D : Digraph V)
    [Std.Irrefl D.Adj] [DecidableRel D.Adj] :
    IsKFVD D (kfvdAlgo D).sol ∧
      (kfvdAlgo D).val = (kfvdAlgo D).sol.card ∧
      (kfvdAlgo D).val = kfvdNum D ∧
      ((kfvdAlgo D).leaves.length : ℝ) ≤ kfvdBase ^ (Fintype.card V) ∧
      ((kfvdAlgo D).nodeCount : ℝ) ≤ (4 * (Fintype.card V : ℝ) + 1) * kfvdBase ^ (Fintype.card V) ∧
      ((kfvdAlgo D).workSteps : ℝ) ≤
        (((Fintype.card V : ℝ) + 1) ^ 4 + 1) * (4 * (Fintype.card V : ℝ) + 1) *
          kfvdBase ^ (Fintype.card V) := by
  have hcor := kfvdAlgo_correct D
  have hcmp := kfvdBranch_complexity D Finset.univ Finset.univ (Finset.Subset.refl _)
  rw [← kfvdAlgo_eq_kfvdBranch] at hcmp
  have hsp := reduceRR23_spec D Finset.univ Finset.univ
  set m := phi4 (reduceRR23 D Finset.univ Finset.univ).1 (reduceRR23 D Finset.univ Finset.univ).2.1
  have hphi_univ : phi4 (Finset.univ : Finset V) Finset.univ = 4 * Fintype.card V := by
    rw [phi4_eq_three_mul_card_add (Finset.Subset.refl _), Finset.card_univ]
    omega
  have hm_le : m ≤ 4 * Fintype.card V := hphi_univ ▸ hsp.2.2.2.2.1
  have hpow_le : branchBase4 ^ m ≤ kfvdBase ^ (Fintype.card V) :=
    (pow_le_pow_right₀ one_le_branchBase4 hm_le).trans
      (branchBase4_pow_four_mul_le (Fintype.card V))
  have hleaves : ((kfvdAlgo D).leaves.length : ℝ) ≤ kfvdBase ^ (Fintype.card V) :=
    hcmp.1.trans hpow_le
  have hm_cast : (m : ℝ) + 1 ≤ 4 * (Fintype.card V : ℝ) + 1 := by
    exact_mod_cast (by omega : m + 1 ≤ 4 * Fintype.card V + 1)
  have hnodes : ((kfvdAlgo D).nodeCount : ℝ) ≤
      (4 * (Fintype.card V : ℝ) + 1) * kfvdBase ^ (Fintype.card V) := by
    have h1 := hcmp.2.1
    have h2 : (m + 1 : ℝ) * branchBase4 ^ m ≤
        (4 * (Fintype.card V : ℝ) + 1) * kfvdBase ^ (Fintype.card V) :=
      mul_le_mul hm_cast hpow_le (pow_nonneg branchBase4_pos.le m) (by positivity)
    exact h1.trans h2
  have hwork_nat := hcmp.2.2 (Fintype.card V) (by simp)
  have hwork : ((kfvdAlgo D).workSteps : ℝ) ≤
      (((Fintype.card V : ℝ) + 1) ^ 4 + 1) * (4 * (Fintype.card V : ℝ) + 1) *
        kfvdBase ^ (Fintype.card V) := by
    have hcast : ((kfvdAlgo D).workSteps : ℝ) ≤
        (((Fintype.card V : ℝ) + 1) ^ 4 + 1) * ((kfvdAlgo D).nodeCount : ℝ) := by
      exact_mod_cast hwork_nat
    have hmul : (((Fintype.card V : ℝ) + 1) ^ 4 + 1) * ((kfvdAlgo D).nodeCount : ℝ) ≤
        (((Fintype.card V : ℝ) + 1) ^ 4 + 1) *
          ((4 * (Fintype.card V : ℝ) + 1) * kfvdBase ^ (Fintype.card V)) :=
      mul_le_mul_of_nonneg_left hnodes (by positivity)
    linarith
  exact ⟨hcor.1, hcor.2.1, hcor.2.2, hleaves, hnodes, hwork⟩

private theorem minimal_kfvd_upper_bound_of_linearOrder [Fintype V] [LinearOrder V]
    (D : Digraph V) [Std.Irrefl D.Adj] :
    ((minimalKFVDs D).card : ℝ) ≤ kfvdBase ^ (Fintype.card V) := by
  classical
  have hsub : minimalKFVDs D ⊆ (kfvdAlgo D).leaves.toFinset := by
    intro S hS
    rw [List.mem_toFinset]
    exact kfvdAlgo_mem_leaves_of_isMinimalKFVD (mem_minimalKFVDs_iff.mp hS)
  have hcard : (minimalKFVDs D).card ≤ (kfvdAlgo D).leaves.length :=
    (Finset.card_le_card hsub).trans (List.toFinset_card_le _)
  have hle : ((minimalKFVDs D).card : ℝ) ≤ ((kfvdAlgo D).leaves.length : ℝ) := by
    exact_mod_cast hcard
  exact hle.trans (theorem3_algorithm_upper_bound D).2.2.2.1

/-- `Theorem 5` (`thm:kfvd_enum_upper`): every finite loopless digraph `D` on `n` vertices has at
most `1.4549^n` inclusion-wise minimal knot-free vertex deletion sets (order-independent). -/
theorem theorem5_minimal_kfvd_upper_bound [Fintype V] [DecidableEq V] (D : Digraph V)
    [Std.Irrefl D.Adj] :
    ((minimalKFVDs D).card : ℝ) ≤ kfvdBase ^ (Fintype.card V) := by
  classical
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let D' : Digraph (Fin (Fintype.card V)) := ⟨fun i j ↦ D.Adj (e i) (e j)⟩
  have : Std.Irrefl D'.Adj := ⟨fun i h ↦ irrefl (e i) h⟩
  have hbound := minimal_kfvd_upper_bound_of_linearOrder D'
  rw [Fintype.card_fin] at hbound
  have hkf_iff : ∀ S : Finset V, IsKFVD D S ↔ IsKFVD D' (S.map e.symm.toEmbedding) := by
    intro S
    have himg : ∀ W : Finset V,
        IsKnotFreeIn D W ↔ IsKnotFreeIn D' (W.map e.symm.toEmbedding) := by
      intro W
      have hreach : ∀ {u v : V},
          ReachesIn D W u v ↔
            ReachesIn D' (W.map e.symm.toEmbedding) (e.symm u) (e.symm v) := by
        intro u v
        constructor
        · intro h
          induction h with
          | refl => exact reachesIn_refl D' _ _
          | tail _ hstep ih =>
            refine reachesIn_trans ih (reachesIn_single ?_ ?_ ?_)
            · exact Finset.mem_map.mpr ⟨_, hstep.1, rfl⟩
            · exact Finset.mem_map.mpr ⟨_, hstep.2.1, rfl⟩
            · simp [D', e, hstep.2.2]
        · intro h
          have hgen : ∀ a b, ReachesIn D' (W.map e.symm.toEmbedding) a b →
              ReachesIn D W (e a) (e b) := by
            intro a b hr
            induction hr with
            | refl => exact reachesIn_refl D _ _
            | @tail b' c' _ hstep ih =>
              obtain ⟨x, hxW, hx_eq⟩ := Finset.mem_map.mp hstep.1
              obtain ⟨y, hyW, hy_eq⟩ := Finset.mem_map.mp hstep.2.1
              have hxe : e b' = x := by rw [← hx_eq]; simp [e]
              have hye : e c' = y := by rw [← hy_eq]; simp [e]
              exact reachesIn_trans ih (reachesIn_single (hxe ▸ hxW) (hye ▸ hyW) hstep.2.2)
          simpa [e] using hgen _ _ h
      constructor
      · intro hkf K' hK'
        let K := K'.map e.toEmbedding
        apply hkf K
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro v hv
          obtain ⟨i, hiK', rfl⟩ := Finset.mem_map.mp hv
          obtain ⟨w, hwW, hw_eq⟩ := Finset.mem_map.mp (hK'.subset hiK')
          have : e i = w := by rw [← hw_eq]; simp [e]
          exact this ▸ hwW
        · simpa [K] using hK'.two_le_card
        · intro u hu v hv
          obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hu
          obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hv
          have hsc := hK'.stronglyConnected i hi j hj
          exact ⟨hreach.mpr (by simpa [e] using hsc.fwd),
            hreach.mpr (by simpa [e] using hsc.bwd)⟩
        · intro u hu w hw hadj
          obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hu
          have hw' : e.symm w ∈ W.map e.symm.toEmbedding := Finset.mem_map.mpr ⟨w, hw, rfl⟩
          have hadj' : D'.Adj i (e.symm w) := by simpa [D', e] using hadj
          have hmem := hK'.closed_out i hi (e.symm w) hw' hadj'
          exact Finset.mem_map.mpr ⟨e.symm w, hmem, by simp [e]⟩
      · intro hkf K hK
        let K' := K.map e.symm.toEmbedding
        apply hkf K'
        refine ⟨Finset.map_subset_map.mpr hK.subset, by simpa [K'] using hK.two_le_card, ?_, ?_⟩
        · intro i hi j hj
          obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hi
          obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hj
          have hsc := hK.stronglyConnected u hu v hv
          exact ⟨hreach.mp hsc.fwd, hreach.mp hsc.bwd⟩
        · intro i hi j hj hadj
          obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hi
          obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hj
          have hadj' : D.Adj u w := by simpa [D', e] using hadj
          exact Finset.mem_map.mpr ⟨w, hK.closed_out u hu w hw hadj', rfl⟩
    have hsdiff : (Finset.univ \ S).map e.symm.toEmbedding =
        Finset.univ \ S.map e.symm.toEmbedding := by
      ext i
      simp only [Finset.mem_map, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨v, hvS, rfl⟩ hmem
        obtain ⟨w, hwS, hw_eq⟩ := hmem
        exact hvS (e.symm.injective hw_eq ▸ hwS)
      · intro hnot
        refine ⟨e i, fun heS ↦ hnot ⟨e i, heS, by simp [e]⟩, by simp [e]⟩
    rw [isKFVD_iff_isKnotFreeIn, isKFVD_iff_isKnotFreeIn, ← hsdiff]
    exact himg (Finset.univ \ S)
  have hmin_iff : ∀ S : Finset V,
      IsMinimalKFVD D S ↔ IsMinimalKFVD D' (S.map e.symm.toEmbedding) := by
    intro S
    constructor
    · intro h
      refine ⟨(hkf_iff S).mp h.kfvd, fun T' hss hT' ↦ ?_⟩
      let T := T'.map e.toEmbedding
      have hT_map : T.map e.symm.toEmbedding = T' := by ext i; simp [T, e]
      have hss' : T ⊂ S := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, fun heq ↦ hss.ne ?_⟩
        · intro v hv
          obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hv
          obtain ⟨w, hwS, hw_eq⟩ := Finset.mem_map.mp (hss.subset hi)
          have : e i = w := by rw [← hw_eq]; simp [e]
          exact this ▸ hwS
        · rw [← hT_map, heq]
      exact h.minimal T hss' ((hkf_iff T).mpr (hT_map ▸ hT'))
    · intro h
      refine ⟨(hkf_iff S).mpr h.kfvd, fun T hss hT ↦ ?_⟩
      have hss' : T.map e.symm.toEmbedding ⊂ S.map e.symm.toEmbedding := by
        refine Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.map_subset_map.mpr hss.subset, fun heq ↦ ?_⟩
        apply hss.ne
        ext v
        have hv : e.symm v ∈ T.map e.symm.toEmbedding ↔
            e.symm v ∈ S.map e.symm.toEmbedding := by rw [heq]
        simpa using hv
      exact h.minimal _ hss' ((hkf_iff T).mp hT)
  have hcard_eq : (minimalKFVDs D).card = (minimalKFVDs D').card := by
    refine Finset.card_bij (fun S _ ↦ S.map e.symm.toEmbedding) ?_ ?_ ?_
    · intro S hS
      exact mem_minimalKFVDs_iff.mpr ((hmin_iff S).mp (mem_minimalKFVDs_iff.mp hS))
    · intro S₁ _ S₂ _ heq
      ext v
      have : e.symm v ∈ S₁.map e.symm.toEmbedding ↔
          e.symm v ∈ S₂.map e.symm.toEmbedding := by rw [heq]
      simpa using this
    · intro T hT
      refine ⟨T.map e.toEmbedding, ?_, by ext i; simp [e]⟩
      refine mem_minimalKFVDs_iff.mpr ((hmin_iff _).mpr ?_)
      have hEq : (T.map e.toEmbedding).map e.symm.toEmbedding = T := by ext i; simp [e]
      rw [hEq]
      exact mem_minimalKFVDs_iff.mp hT
  have hcast : ((minimalKFVDs D).card : ℝ) = ((minimalKFVDs D').card : ℝ) := by
    exact_mod_cast hcard_eq
  exact hcast ▸ hbound

end Papers.arxiv_2303_10866
