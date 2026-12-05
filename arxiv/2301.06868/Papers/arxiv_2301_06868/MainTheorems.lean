module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jarkko Kari, "Expansivity and periodicity
   in algebraic subshifts", arXiv:2301.06868 (v1), https://arxiv.org/abs/2301.06868v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_06868.AnnihilatorDecomposition
public import Papers.arxiv_2301_06868.Expansivity

/-!
# Sufficient Conditions for Expansivity and Strong Periodicity from Periodizers

Formalization of Section 4 (`\label{sec:expansivity}`, lines 581–714) of Jarkko Kari,
*Expansivity and periodicity in algebraic subshifts* (`arXiv:2301.06868v1`).

## Main declarations

- `Papers.arxiv_2301_06868.exists_common_period_along_of_all_periodic`,
  `Papers.arxiv_2301_06868.finite_and_common_period_of_all_stronglyPeriodic`,
  `Papers.arxiv_2301_06868.exists_common_coord_period_of_mem_subshiftPeriodizerIdeal`:
  compactness and finiteness of subshifts consisting of strongly periodic configurations and
  existence of a common coordinate period for $fc$ across all $c \in X$ when $f \in \mathrm{Per}(X)$
  (Section 4, lines 600–608).
- `Papers.arxiv_2301_06868.exists_annihilator_supp_inter_subspace_eq_singleton_zero`,
  `Papers.arxiv_2301_06868.exists_prod_diffBinomialC_not_mem_subspace_of_periodizer`,
  `Papers.arxiv_2301_06868.isExpansiveSubspace_of_periodizer_supp_inter_eq_zero`:
  Theorem 3 (`\label{thm:main}`, lines 583–616), lifting a periodizer satisfying
  $\mathrm{Supp}(f) \cap S = \{\vec{0}\}$ to an annihilator with the same support intersection,
  decomposing into a product of difference binomials outside $S$, and deducing expansivity when
  $\dim S = d - 1$.
- `Papers.arxiv_2301_06868.finite_and_stronglyPeriodic_of_unique_inner_periodizer` and
`Papers.arxiv_2301_06868.finite_and_stronglyPeriodic_of_periodizer_supp_inter_hyperplane_eq_zero`
  establish Corollary 1 (`\label{cor:maincor}`, lines 620–630): forced finiteness and strong
  periodicity when every direction has a periodizer with a uniquely extreme support vector (or
  hyperplane intersection $\{\vec{0}\}$).
- `Papers.arxiv_2301_06868.exists_finite_subspaces_containing_nonExpansive`,
  `Papers.arxiv_2301_06868.finite_nonExpansive_hyperplanes_of_codim_two_periodizer`:
  Corollary 2 (lines 674–712), bounding all $(d-1)$-dimensional non-expansive subspaces above a
  finite collection of $(k+1)$-dimensional subspaces when every $k$-dimensional subspace admits a
  periodizer intersecting it in $\{\vec{0}\}$, and finiteness of non-expansive hyperplanes when
  $k = d - 2$.

## Source correspondence

- Source file: `DLT_arXiv.tex` (`arXiv:2301.06868v1`)
- Section 4 (`\label{sec:expansivity}`, lines 583–712): Theorem 3 (`\label{thm:main}`, lines
  583–616), Corollary 1 (`\label{cor:maincor}`, lines 620–630), and Corollary 2 (lines 674–712).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_06868

open Finset Function Ideal Set Topology
open scoped BigOperators InnerProductSpace

variable {d : ℕ}

/-! ### Finiteness and common period of strongly periodic subshifts -/

private lemma isCompact_of_isClosed_of_hasFiniteAlphabet_gen {α : Type*} [TopologicalSpace α]
    {Y : Set (Grid d → α)} (hclosed : IsClosed Y) (hfin : HasFiniteAlphabet Y) :
    IsCompact Y :=
  (isCompact_univ_pi fun _ : Grid d ↦ hfin.isCompact).of_isClosed_subset hclosed
    fun _ hy u _ ↦ Set.mem_biUnion hy (Set.mem_range_self u)

private lemma isClosed_sep_ne_of_hasFiniteAlphabet {α : Type*} [TopologicalSpace α] [T2Space α]
    {Y : Set (Grid d → α)} (hclosed : IsClosed Y) (hfin : HasFiniteAlphabet Y)
    (u₁ u₂ : Grid d) :
    IsClosed {y ∈ Y | y u₁ ≠ y u₂} := by
  let A : Set α := ⋃ y ∈ Y, Set.range y
  let O : Set (α × α) := {p ∈ A ×ˢ A | p.1 ≠ p.2}
  have hO_fin : O.Finite := (hfin.prod hfin).sep _
  have hO_closed : IsClosed O := hO_fin.isClosed
  have hcont : Continuous (fun y : Grid d → α ↦ (y u₁, y u₂)) :=
    (continuous_apply u₁).prodMk (continuous_apply u₂)
  have heq : {y ∈ Y | y u₁ ≠ y u₂} = Y ∩ (fun y : Grid d → α ↦ (y u₁, y u₂)) ⁻¹' O := by
    ext y
    simp only [O, A, Set.mem_sep_iff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod,
      Set.mem_iUnion, Set.mem_range, exists_prop, and_congr_right_iff]
    intro hy
    exact ⟨fun hne ↦ ⟨⟨⟨y, hy, u₁, rfl⟩, ⟨y, hy, u₂, rfl⟩⟩, hne⟩, fun h ↦ h.2⟩
  rw [heq]
  exact hclosed.inter (hO_closed.preimage hcont)

private lemma exists_neg_window_of_periodic_along {α : Type*} [TopologicalSpace α] [T2Space α]
    {Y : Set (Grid d → α)} (hclosed : IsClosed Y) (hfin : HasFiniteAlphabet Y) (e : Grid d)
    (hper : ∀ y ∈ Y, ∃ p : ℕ, 0 < p ∧ IsPeriodicWith y ((p : ℤ) • e))
    (k : ℕ) :
    ∃ M : ℕ, ∀ z ∈ Y,
      (∀ j ∈ Finset.Icc (-(M : ℤ)) (-1), z ((j + (k : ℤ)) • e) = z (j • e)) →
        z ((k : ℤ) • e) = z 0 := by
  classical
  have hK : IsCompact Y := isCompact_of_isClosed_of_hasFiniteAlphabet_gen hclosed hfin
  let K₀ : Set (Grid d → α) := {z ∈ Y | z ((k : ℤ) • e) ≠ z 0}
  have hK₀_comp : IsCompact K₀ :=
    hK.of_isClosed_subset (isClosed_sep_ne_of_hasFiniteAlphabet hclosed hfin ((k : ℤ) • e) 0)
      fun _ hz ↦ hz.1
  let U : ℤ → Set (Grid d → α) := fun j ↦ {z : Grid d → α | z ((j + (k : ℤ)) • e) ≠ z (j • e)}
  have hU_open : ∀ j : ℤ, IsOpen (U j) := fun j ↦
    isOpen_ne_fun (continuous_apply ((j + (k : ℤ)) • e)) (continuous_apply (j • e))
  have hcov : K₀ ⊆ ⋃ j ∈ {j : ℤ | j < 0}, U j := by
    intro z ⟨hzY, hzne⟩
    obtain ⟨p, hp_pos, hp_per⟩ := hper z hzY
    rw [Set.mem_iUnion₂]
    refine ⟨-(p : ℤ), neg_lt_zero.mpr (Int.natCast_pos.mpr hp_pos), ?_⟩
    intro heq
    have h1 : z ((-(p : ℤ) + (k : ℤ)) • e) = z ((k : ℤ) • e) := by
      have h := isPeriodicWith_iff.mp hp_per ((-(p : ℤ) + (k : ℤ)) • e)
      have hadd : (-(p : ℤ) + (k : ℤ)) • e + (p : ℤ) • e = (k : ℤ) • e := by
        rw [← add_smul, neg_add_cancel_comm]
      rw [hadd] at h
      exact h.symm
    have h2 : z (-(p : ℤ) • e) = z 0 := by
      have h := isPeriodicWith_iff.mp hp_per (-(p : ℤ) • e)
      have hadd : -(p : ℤ) • e + (p : ℤ) • e = 0 := by
        rw [← add_smul, neg_add_cancel, zero_smul]
      rw [hadd] at h
      exact h.symm
    exact hzne (h1.symm.trans (heq.trans h2))
  obtain ⟨J_set, hJ_sub, hJ_fin, hJ_cov⟩ :=
    hK₀_comp.elim_finite_subcover_image (fun j _ ↦ hU_open j) hcov
  let J : Finset ℤ := hJ_fin.toFinset
  let M : ℕ := J.sup Int.natAbs
  refine ⟨M, fun z hzY hagree ↦ ?_⟩
  by_contra hne
  have hzK₀ : z ∈ K₀ := ⟨hzY, hne⟩
  rcases Set.mem_iUnion₂.mp (hJ_cov hzK₀) with ⟨j, hjJ, hzj⟩
  have hj_lt : j < 0 := hJ_sub hjJ
  have hj_le_M : j.natAbs ≤ M := Finset.le_sup (f := Int.natAbs) (hJ_fin.mem_toFinset.mpr hjJ)
  have hj_Icc : j ∈ Finset.Icc (-(M : ℤ)) (-1) := by
    rw [Finset.mem_Icc]
    have h1 : (j.natAbs : ℤ) ≤ (M : ℤ) := Nat.cast_le.mpr hj_le_M
    omega
  exact hzj (hagree j hj_Icc)

/-- In a closed, translation-invariant configuration set $Y \subseteq \alpha^{\mathbb{Z}^d}$ over a
$T_2$ space $\alpha$ with a finite alphabet, if every configuration $y \in Y$ is periodic along a
vector $\vec{e} \in \mathbb{Z}^d$, then there exists a single positive integer $K > 0$ such that
every $y \in Y$ is $K\vec{e}$-periodic. -/
theorem exists_common_period_along_of_all_periodic {α : Type*} [TopologicalSpace α] [T2Space α]
    {Y : Set (Grid d → α)} (hclosed : IsClosed Y)
    (hshift : ∀ t : Grid d, MapsTo (translate t) Y Y) (hfin : HasFiniteAlphabet Y)
    (e : Grid d) (hper : ∀ y ∈ Y, ∃ k : ℕ, 0 < k ∧ IsPeriodicWith y ((k : ℤ) • e)) :
    ∃ K : ℕ, 0 < K ∧ ∀ y ∈ Y, IsPeriodicWith y ((K : ℤ) • e) := by
  classical
  have hK : IsCompact Y := isCompact_of_isClosed_of_hasFiniteAlphabet_gen hclosed hfin
  have hM : ∀ k : {k : ℕ // 0 < k}, ∃ M : ℕ, ∀ z ∈ Y,
      (∀ j ∈ Finset.Icc (-(M : ℤ)) (-1), z ((j + (k.1 : ℤ)) • e) = z (j • e)) →
        z ((k.1 : ℤ) • e) = z 0 :=
    fun k ↦ exists_neg_window_of_periodic_along hclosed hfin e hper k.1
  choose M hM_spec using hM
  let V : {k : ℕ // 0 < k} → Set (Grid d → α) := fun k ↦
    ⋂ j ∈ Finset.Icc (-(M k : ℤ)) (-1), {z ∈ Y | z ((j + (k.1 : ℤ)) • e) ≠ z (j • e)}ᶜ
  have hV_open : ∀ k : {k : ℕ // 0 < k}, IsOpen (V k) := fun k ↦
    (Finset.Icc (-(M k : ℤ)) (-1)).finite_toSet.isOpen_biInter fun j _ ↦
      (isClosed_sep_ne_of_hasFiniteAlphabet hclosed hfin ((j + (k.1 : ℤ)) • e) (j • e)).isOpen_compl
  have hV_per : ∀ (k : {k : ℕ // 0 < k}) {y : Grid d → α},
      y ∈ Y → y ∈ V k → ∀ n : ℤ, y ((n + (k.1 : ℤ)) • e) = y (n • e) := by
    intro k y hyY hyV
    have hy_neg : ∀ j ∈ Finset.Icc (-(M k : ℤ)) (-1), y ((j + (k.1 : ℤ)) • e) = y (j • e) := by
      intro j hj
      have hjV := Set.mem_iInter₂.mp hyV j hj
      by_contra hne
      exact hjV ⟨hyY, hne⟩
    have hy_nat : ∀ m : ℕ, y (((m : ℤ) + (k.1 : ℤ)) • e) = y ((m : ℤ) • e) := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        let z : Grid d → α := translate ((m : ℤ) • e) y
        have hzY : z ∈ Y := hshift ((m : ℤ) • e) hyY
        have hz0 : z ((k.1 : ℤ) • e) = z 0 := by
          refine hM_spec k z hzY fun j hj ↦ ?_
          rw [Finset.mem_Icc] at hj
          simp only [z, translate_apply, ← add_smul]
          by_cases hmj : (m : ℤ) + j < 0
          · have hmem : (m : ℤ) + j ∈ Finset.Icc (-(M k : ℤ)) (-1) := by
              rw [Finset.mem_Icc]; omega
            have h := hy_neg ((m : ℤ) + j) hmem
            simpa [add_assoc, add_comm, add_left_comm] using h
          · let m' : ℕ := ((m : ℤ) + j).toNat
            have hm'_eq : (m' : ℤ) = (m : ℤ) + j := Int.toNat_of_nonneg (not_lt.mp hmj)
            have hm'_lt : m' < m := by omega
            have h := ih m' hm'_lt
            rw [hm'_eq] at h
            simpa [add_assoc, add_comm, add_left_comm] using h
        have hadd : (k.1 : ℤ) • e + (m : ℤ) • e = ((m : ℤ) + (k.1 : ℤ)) • e := by
          rw [← add_smul, add_comm]
        simpa only [z, translate_apply, zero_add, hadd] using hz0
    intro n
    obtain ⟨p, hp_pos, hp_per⟩ := hper y hyY
    let m : ℕ := (n + (n.natAbs : ℤ) * (p : ℤ)).toNat
    have hm_nonneg : 0 ≤ n + (n.natAbs : ℤ) * (p : ℤ) := by
      have h1 : 1 ≤ (p : ℤ) := Int.natCast_pos.mpr hp_pos
      have h2 : -n ≤ (n.natAbs : ℤ) := by omega
      nlinarith
    have hm_eq : (m : ℤ) = n + (n.natAbs : ℤ) * (p : ℤ) := Int.toNat_of_nonneg hm_nonneg
    have hper_np : IsPeriodicWith y (((n.natAbs : ℤ) * (p : ℤ)) • e) := by
      rw [mul_smul]
      exact hp_per.zsmul (n.natAbs : ℤ)
    have h1 : y (((m : ℤ) + (k.1 : ℤ)) • e) = y ((n + (k.1 : ℤ)) • e) := by
      have h := isPeriodicWith_iff.mp hper_np ((n + (k.1 : ℤ)) • e)
      rw [← add_smul] at h
      have hadd : n + (k.1 : ℤ) + (n.natAbs : ℤ) * (p : ℤ) = (m : ℤ) + (k.1 : ℤ) := by linarith
      rwa [hadd] at h
    have h2 : y ((m : ℤ) • e) = y (n • e) := by
      have h := isPeriodicWith_iff.mp hper_np (n • e)
      rw [← add_smul, ← hm_eq] at h
      exact h
    rw [← h1, hy_nat m, h2]
  have hcov : Y ⊆ ⋃ k : {k : ℕ // 0 < k}, V k := by
    intro y hyY
    obtain ⟨k, hk_pos, hk_per⟩ := hper y hyY
    rw [Set.mem_iUnion]
    refine ⟨⟨k, hk_pos⟩, Set.mem_iInter₂.mpr fun j _ ⟨_, hne⟩ ↦ hne ?_⟩
    rw [add_smul]
    exact isPeriodicWith_iff.mp hk_per (j • e)
  obtain ⟨s, hs_cov⟩ := hK.elim_finite_subcover V hV_open hcov
  let K : ℕ := ∏ k ∈ s, k.1
  have hK_pos : 0 < K := Finset.prod_pos fun k _ ↦ k.2
  refine ⟨K, hK_pos, fun y hyY ↦ ?_⟩
  rw [isPeriodicWith_iff]
  intro u
  have huyY : translate u y ∈ Y := hshift u hyY
  rcases Set.mem_iUnion₂.mp (hs_cov huyY) with ⟨k, hks, huyV⟩
  have hstep : ∀ n : ℤ, translate u y ((n + (k.1 : ℤ)) • e) = translate u y (n • e) :=
    hV_per k huyY huyV
  have hstep_mult : ∀ r : ℕ, translate u y (((r : ℤ) * (k.1 : ℤ)) • e) = translate u y 0 := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      have hadd : (((r + 1 : ℕ) : ℤ) * (k.1 : ℤ)) = (r : ℤ) * (k.1 : ℤ) + (k.1 : ℤ) := by
        push_cast; ring
      rw [hadd, hstep ((r : ℤ) * (k.1 : ℤ)), ih]
  rcases Finset.dvd_prod_of_mem (fun x : {k : ℕ // 0 < k} ↦ x.1) hks with ⟨r, hr⟩
  have hKr : (K : ℤ) = (r : ℤ) * (k.1 : ℤ) := by
    dsimp [K]; rw [hr]; push_cast; ring
  have h0 := hstep_mult r
  rw [← hKr] at h0
  simpa [translate_apply, add_comm] using h0

/-- A closed, translation-invariant configuration set $Y \subseteq \alpha^{\mathbb{Z}^d}$ over a
$T_2$ space $\alpha$ with a finite alphabet in which every configuration is strongly periodic is
finite and admits a single positive coordinate period $k > 0$ common to all $y \in Y$ and all
coordinate directions $\vec{e}_1, \dots, \vec{e}_d$. -/
theorem finite_and_common_period_of_all_stronglyPeriodic {α : Type*} [TopologicalSpace α]
    [T2Space α] {Y : Set (Grid d → α)} (hclosed : IsClosed Y)
    (hshift : ∀ t : Grid d, MapsTo (translate t) Y Y) (hfin : HasFiniteAlphabet Y)
    (hper : ∀ y ∈ Y, IsStronglyPeriodic y) :
    Y.Finite ∧ ∃ k : ℕ, 0 < k ∧
      ∀ y ∈ Y, ∀ i : Fin d, IsPeriodicWith y ((k : ℤ) • stdBasisInt d i) := by
  classical
  have hcoord : ∀ i : Fin d, ∃ k : ℕ, 0 < k ∧
      ∀ y ∈ Y, IsPeriodicWith y ((k : ℤ) • stdBasisInt d i) := by
    intro i
    refine exists_common_period_along_of_all_periodic hclosed hshift hfin (stdBasisInt d i)
      fun y hy ↦ ?_
    rcases exists_coord_period_of_isStronglyPeriodic (hper y hy) with ⟨k, hk_pos, hk_per⟩
    exact ⟨k, hk_pos, hk_per i⟩
  choose k hk_pos hk_per using hcoord
  let K : ℕ := ∏ i : Fin d, k i
  have hK_pos : 0 < K := Finset.prod_pos fun i _ ↦ hk_pos i
  have hK_per : ∀ y ∈ Y, ∀ i : Fin d, IsPeriodicWith y ((K : ℤ) • stdBasisInt d i) := by
    intro y hy i
    rcases Finset.dvd_prod_of_mem k (Finset.mem_univ i) with ⟨r, hr⟩
    have hmul : (K : ℤ) • stdBasisInt d i = (r : ℤ) • ((k i : ℤ) • stdBasisInt d i) := by
      dsimp [K]; rw [hr, mul_comm, ← mul_smul]; push_cast; rfl
    rw [hmul]
    exact (hk_per i y hy).zsmul (r : ℤ)
  refine ⟨?_, K, hK_pos, hK_per⟩
  let B : Finset (Grid d) := Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc 0 (K : ℤ))
  let A : Set α := ⋃ y ∈ Y, Set.range y
  have : Finite A := hfin
  let res : Y → (B → A) := fun y x ↦ ⟨y.1 x.1, Set.mem_biUnion y.2 (Set.mem_range_self x.1)⟩
  have hres_inj : Injective res := by
    intro y₁ y₂ h
    ext u
    let v : Grid d := fun i ↦ u i % (K : ℤ)
    have hvB : v ∈ B := by
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_Icc]
      have hK_int : (0 : ℤ) < (K : ℤ) := Int.natCast_pos.mpr hK_pos
      exact ⟨Int.emod_nonneg (u i) hK_int.ne', (Int.emod_lt_of_pos (u i) hK_int).le⟩
    have hsum_per : ∀ {y : Grid d → α}, y ∈ Y →
        ∀ s : Finset (Fin d),
          IsPeriodicWith y (∑ i ∈ s, (u i / (K : ℤ)) • ((K : ℤ) • stdBasisInt d i)) := by
      intro y hy s
      induction s using Finset.cons_induction with
      | empty => exact IsPeriodicWith.zero y
      | cons i s his ih =>
        rw [Finset.sum_cons]
        exact ((hK_per y hy i).zsmul (u i / (K : ℤ))).add ih
    have hu_decomp : u = v + ∑ i : Fin d, (u i / (K : ℤ)) • ((K : ℤ) • stdBasisInt d i) := by
      ext j
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, stdBasisInt_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, v]
      have hdiv := Int.mul_ediv_add_emod (u j) (K : ℤ)
      linarith
    have hy₁ : y₁.1 u = y₁.1 v := by
      conv_lhs => rw [hu_decomp]
      exact isPeriodicWith_iff.mp (hsum_per y₁.2 Finset.univ) v
    have hy₂ : y₂.1 u = y₂.1 v := by
      conv_lhs => rw [hu_decomp]
      exact isPeriodicWith_iff.mp (hsum_per y₂.2 Finset.univ) v
    have hv_eq : y₁.1 v = y₂.1 v := congrArg Subtype.val (congrFun h ⟨v, hvB⟩)
    rw [hy₁, hv_eq, hy₂]
  exact Set.finite_coe_iff.mp (Finite.of_injective res hres_inj)

private lemma continuous_convolveC (f : LaurentPolyC d) : Continuous (convolveC f) := by
  refine continuous_pi fun u ↦ ?_
  have hEq : (fun c : IntConfig d ↦ convolveC f c u) =
      (fun p : f.coeff.support → ℤ ↦ ∑ v : f.coeff.support, f.coeff v.1 * (p v : ℂ)) ∘
        (fun c : IntConfig d ↦ fun v : f.coeff.support ↦ c (u - v.1)) := by
    ext c; exact (Finset.sum_attach f.coeff.support (fun v ↦ f.coeff v * (c (u - v) : ℂ))).symm
  rw [hEq]
  exact continuous_of_discreteTopology.comp (continuous_pi fun v ↦ continuous_apply (u - v.1))

private lemma hasFiniteAlphabet_image_convolveC {X : Set (IntConfig d)} (hfin : HasFiniteAlphabet X)
    (f : LaurentPolyC d) :
    HasFiniteAlphabet ((convolveC f) '' X) := by
  classical
  let A : Set ℤ := ⋃ c ∈ X, Set.range c
  have : Finite A := hfin
  let Φ : (f.coeff.support → A) → ℂ :=
    fun p ↦ ∑ v : f.coeff.support, f.coeff v.1 * ((p v).1 : ℂ)
  refine (Set.finite_range Φ).subset ?_
  intro z hz
  simp only [Set.mem_iUnion, Set.mem_image, Set.mem_range, exists_prop] at hz
  rcases hz with ⟨_, ⟨c, hcX, rfl⟩, u, rfl⟩
  refine ⟨fun v ↦ ⟨c (u - v.1), Set.mem_biUnion hcX (Set.mem_range_self (u - v.1))⟩, ?_⟩
  simp only [Φ, convolveC_apply]
  exact Finset.sum_attach f.coeff.support (fun v ↦ f.coeff v * (c (u - v) : ℂ))

/-- For a closed, translation-invariant set of integer configurations $X$ with a finite alphabet and
a periodizer $f \in \mathrm{Per}(X)$, there exists a positive integer $k > 0$ such that
$f(\vec{x})(\vec{x}^{k\vec{e}_i} - 1) \in \mathrm{Ann}(X)$ for all coordinate directions
$i \in \{1, \dots, d\}$. -/
theorem exists_common_coord_period_of_mem_subshiftPeriodizerIdeal {X : Set (IntConfig d)}
    (hclosed : IsClosed X) (hshift : ∀ t : Grid d, MapsTo (translate t) X X)
    (hfin : HasFiniteAlphabet X) {f : LaurentPolyC d} (hf : f ∈ subshiftPeriodizerIdeal X) :
    ∃ k : ℕ, 0 < k ∧ ∀ i : Fin d,
      f * diffBinomialC d ((k : ℤ) • stdBasisInt d i) ∈ subshiftAnnihilatorIdeal X := by
  let Y : Set (ComplexConfig d) := (convolveC f) '' X
  have hK : IsCompact X := isCompact_of_isClosed_of_hasFiniteAlphabet hclosed hfin
  have hY_closed : IsClosed Y := (hK.image (continuous_convolveC f)).isClosed
  have hY_shift : ∀ t : Grid d, MapsTo (translate t) Y Y := by
    rintro t _ ⟨c, hcX, rfl⟩
    refine ⟨translate t c, hshift t hcX, ?_⟩
    ext u
    simp only [convolveC_apply, translate_apply, sub_add_eq_add_sub]
  have hY_fin : HasFiniteAlphabet Y := hasFiniteAlphabet_image_convolveC hfin f
  have hY_per : ∀ y ∈ Y, IsStronglyPeriodic y := by
    rintro _ ⟨c, hcX, rfl⟩
    exact mem_subshiftPeriodizerIdeal_iff.mp hf c hcX
  rcases (finite_and_common_period_of_all_stronglyPeriodic hY_closed hY_shift hY_fin hY_per).2 with
    ⟨k, hk_pos, hk_per⟩
  refine ⟨k, hk_pos, fun i ↦ mem_subshiftAnnihilatorIdeal_iff.mpr fun c hcX ↦ ?_⟩
  exact mem_annihilatorIdeal_iff.mp
    (mul_diffBinomialC_mem_annihilatorIdeal_of_isPeriodicWith (hk_per _ ⟨c, hcX, rfl⟩ i))

/-! ### Theorem 3: Annihilator lifting, binomial decomposition outside $S$, and expansivity -/

private lemma exists_stdBasisInt_notMem_of_ne_top
    {S : Submodule ℝ (EuclideanSpace ℝ (Fin d))} (hS : S ≠ ⊤) :
    ∃ i : Fin d, gridToEuclidean (stdBasisInt d i) ∉ S := by
  by_contra! hall
  apply hS
  rw [eq_top_iff]
  intro x _
  have hx : x = ∑ i : Fin d, (x i) • gridToEuclidean (stdBasisInt d i) := by
    ext j
    simp [stdBasisInt_apply]
  rw [hx]
  exact Submodule.sum_mem S fun i _ ↦ S.smul_mem (x i) (hall i)

private lemma diffBinomialC_dvd_nat_zsmul' (v : Grid d) (n : ℕ) :
    diffBinomialC d v ∣ diffBinomialC d ((n : ℤ) • v) := by
  induction n with
  | zero => simp [diffBinomialC_def]
  | succ n ih =>
    have hsplit : diffBinomialC d (((n + 1 : ℕ) : ℤ) • v) =
        uMonomialC d ((n : ℤ) • v) * diffBinomialC d v + diffBinomialC d ((n : ℤ) • v) := by
      simp only [diffBinomialC_def]; push_cast; rw [add_smul, one_smul, ← uMonomialC_mul]; ring
    rw [hsplit]
    exact dvd_add (dvd_mul_left _ _) ih

/-- If $X$ is a closed, translation-invariant, finite-alphabet set of integer configurations,
$S \subsetneq \mathbb{R}^d$ is a proper linear subspace, and $f \in \mathrm{Per}(X)$ satisfies
$\mathrm{Supp}(f) \cap S = \{\vec{0}\}$, then there exists an annihilator $g \in \mathrm{Ann}(X)$
satisfying $\mathrm{Supp}(g) \cap S = \{\vec{0}\}$. -/
theorem exists_annihilator_supp_inter_subspace_eq_singleton_zero {X : Set (IntConfig d)}
    (hclosed : IsClosed X) (hshift : ∀ t : Grid d, MapsTo (translate t) X X)
    (hfin : HasFiniteAlphabet X) {S : Submodule ℝ (EuclideanSpace ℝ (Fin d))} (hS : S ≠ ⊤)
    {f : LaurentPolyC d} (hf : f ∈ subshiftPeriodizerIdeal X) (h0 : (0 : Grid d) ∈ polySupport f)
    (hsupp : ∀ v ∈ polySupport f, gridToEuclidean v ∈ S ↔ v = 0) :
    ∃ g ∈ subshiftAnnihilatorIdeal X, (0 : Grid d) ∈ polySupport g ∧
      ∀ v ∈ polySupport g, gridToEuclidean v ∈ S ↔ v = 0 := by
  classical
  obtain ⟨i, hiS⟩ := exists_stdBasisInt_notMem_of_ne_top hS
  let e : Grid d := stdBasisInt d i
  obtain ⟨k, hk_pos, hk_ann⟩ :=
    exists_common_coord_period_of_mem_subshiftPeriodizerIdeal hclosed hshift hfin hf
  let Bad : Set ℕ :=
    ⋃ v ∈ polySupport f, {m : ℕ | gridToEuclidean (v + ((m * k : ℕ) : ℤ) • e) ∈ S}
  have hBad_fin : Bad.Finite := by
    refine (polySupport f).finite_toSet.biUnion fun v _ ↦ ?_
    refine Set.Subsingleton.finite fun m₁ hm₁ m₂ hm₂ ↦ ?_
    by_contra hne
    have hdiff : (((m₁ : ℝ) - (m₂ : ℝ)) * (k : ℝ)) • gridToEuclidean e ∈ S := by
      have hsub := S.sub_mem hm₁ hm₂
      have heq : gridToEuclidean (v + ((m₁ * k : ℕ) : ℤ) • e) -
          gridToEuclidean (v + ((m₂ * k : ℕ) : ℤ) • e) =
          (((m₁ : ℝ) - (m₂ : ℝ)) * (k : ℝ)) • gridToEuclidean e := by
        ext j
        simp only [PiLp.sub_apply, PiLp.smul_apply, gridToEuclidean_apply, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul]
        push_cast
        ring
      rwa [← heq]
    have hcoef_ne : ((m₁ : ℝ) - (m₂ : ℝ)) * (k : ℝ) ≠ 0 :=
      mul_ne_zero (sub_ne_zero.mpr (Nat.cast_injective.ne hne)) (Nat.cast_ne_zero.mpr hk_pos.ne')
    have hmem := S.smul_mem (((m₁ : ℝ) - (m₂ : ℝ)) * (k : ℝ))⁻¹ hdiff
    rw [inv_smul_smul₀ hcoef_ne] at hmem
    exact hiS hmem
  obtain ⟨m, hm⟩ := hBad_fin.exists_notMem
  have hm_avoid : ∀ v ∈ polySupport f, gridToEuclidean (v + ((m * k : ℕ) : ℤ) • e) ∉ S :=
    fun v hv hmem ↦ hm (Set.mem_biUnion hv hmem)
  let t : Grid d := ((m * k : ℕ) : ℤ) • e
  let g : LaurentPolyC d := f * diffBinomialC d t
  have hg_ann : g ∈ subshiftAnnihilatorIdeal X := by
    have hdvd : diffBinomialC d ((k : ℤ) • e) ∣ diffBinomialC d t := by
      have hmul : t = (m : ℤ) • ((k : ℤ) • e) := by dsimp [t]; rw [← mul_smul]
      rw [hmul]
      exact diffBinomialC_dvd_nat_zsmul' ((k : ℤ) • e) m
    rcases hdvd with ⟨q, hq⟩
    have hg_eq : g = q * (f * diffBinomialC d ((k : ℤ) • e)) := by
      dsimp [g]; rw [hq]; ring
    rw [hg_eq]
    exact (subshiftAnnihilatorIdeal X).mul_mem_left q (hk_ann i)
  have hg_coeff : ∀ w : Grid d, g.coeff w = f.coeff (w - t) - f.coeff w := by
    intro w
    have hg_eq : g = uMonomialC d t * f - f := by dsimp [g]; rw [diffBinomialC_def]; ring
    rw [hg_eq, AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply, coeff_uMonomialC_mul]
  have hg_on_S : ∀ w : Grid d, gridToEuclidean w ∈ S → g.coeff w = -f.coeff w := by
    intro w hwS
    rw [hg_coeff w]
    have hnot : f.coeff (w - t) = 0 := by
      by_contra hne
      have hmem : w - t ∈ polySupport f := mem_polySupport_iff.mpr hne
      have hadd : w - t + t = w := sub_add_cancel w t
      exact hm_avoid (w - t) hmem (by simpa [t, hadd] using hwS)
    rw [hnot, zero_sub]
  have hg0 : (0 : Grid d) ∈ polySupport g := by
    rw [mem_polySupport_iff, hg_on_S 0 (by simp), neg_ne_zero]
    exact mem_polySupport_iff.mp h0
  refine ⟨g, hg_ann, hg0, fun w hw ↦ ⟨fun hwS ↦ ?_, fun hw0 ↦ by simp [hw0]⟩⟩
  rw [mem_polySupport_iff, hg_on_S w hwS, neg_ne_zero, ← mem_polySupport_iff] at hw
  exact (hsupp w hw).mp hwS

/-- Let $X$ be a closed, translation-invariant, finite-alphabet set of integer configurations
and $S \subsetneq \mathbb{R}^d$ be a proper linear subspace. If $f \in \mathrm{Per}(X)$
satisfies $\mathrm{Supp}(f) \cap S = \{\vec{0}\}$, then there exist pairwise linearly independent
vectors $\vec{t}_1, \dots, \vec{t}_m \in \mathbb{Z}^d$ such that $\vec{t}_i \notin S$ for all
$i \in \{1, \dots, m\}$ and
$(\vec{x}^{\vec{t}_1} - 1)\cdots(\vec{x}^{\vec{t}_m} - 1) \in \mathrm{Ann}(X)$. -/
theorem exists_prod_diffBinomialC_not_mem_subspace_of_periodizer {X : Set (IntConfig d)}
    (hclosed : IsClosed X) (hshift : ∀ t : Grid d, MapsTo (translate t) X X)
    (hfin : HasFiniteAlphabet X) {S : Submodule ℝ (EuclideanSpace ℝ (Fin d))} (hS : S ≠ ⊤)
    {f : LaurentPolyC d} (hf : f ∈ subshiftPeriodizerIdeal X) (h0 : (0 : Grid d) ∈ polySupport f)
    (hsupp : ∀ v ∈ polySupport f, gridToEuclidean v ∈ S ↔ v = 0) :
    ∃ (m : ℕ) (t : Fin m → Grid d),
      Pairwise (fun i j ↦ LinearIndependent ℝ ![gridToReal (t i), gridToReal (t j)]) ∧
      (∀ i : Fin m, gridToEuclidean (t i) ∉ S) ∧
      (∏ i : Fin m, diffBinomialC d (t i)) ∈ subshiftAnnihilatorIdeal X := by
  obtain ⟨g, hg_ann, hg0, hg_supp⟩ :=
    exists_annihilator_supp_inter_subspace_eq_singleton_zero hclosed hshift hfin hS hf h0 hsupp
  obtain ⟨m, t, u_supp, hpw, hpar, hprod⟩ :=
    subshift_annihilator_decomposition hfin hg_ann hg0
  refine ⟨m, t, hpw, fun i hiS ↦ ?_, hprod⟩
  rcases hpar i with ⟨hu_mem, hu_ne, _, _, r, hr, htr⟩
  have htr_euc : gridToEuclidean (t i) = r • gridToEuclidean (u_supp i) := by
    ext j
    have hj := congrFun htr j
    simpa [gridToReal_apply, sub_zero] using hj
  have huS : gridToEuclidean (u_supp i) ∈ S := by
    have hsmul := S.smul_mem r⁻¹ hiS
    rwa [htr_euc, inv_smul_smul₀ hr] at hsmul
  exact hu_ne ((hg_supp (u_supp i) hu_mem).mp huS)

private lemma orthogonalHyperplane_ne_top {u : EuclideanSpace ℝ (Fin d)} (hu : u ≠ 0) :
    orthogonalHyperplane u ≠ ⊤ := by
  intro htop
  have hu_mem : u ∈ orthogonalHyperplane u := htop ▸ Submodule.mem_top
  rw [mem_orthogonalHyperplane_iff, inner_self_eq_zero] at hu_mem
  exact hu hu_mem

/-- If $X$ is a closed, translation-invariant, finite-alphabet set of integer configurations,
$S = \langle \vec{u} \rangle^\perp$ with $\vec{u} \neq \vec{0}$, and $f \in \mathrm{Per}(X)$
satisfies $\mathrm{Supp}(f) \cap S = \{\vec{0}\}$, then $S$ is an expansive subspace for $X$. -/
theorem isExpansiveSubspace_of_periodizer_supp_inter_eq_zero {X : Set (IntConfig d)}
    (hclosed : IsClosed X) (hshift : ∀ t : Grid d, MapsTo (translate t) X X)
    (hfin : HasFiniteAlphabet X) {S : Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ≠ 0) (hS : S = orthogonalHyperplane u)
    {f : LaurentPolyC d} (hf : f ∈ subshiftPeriodizerIdeal X) (h0 : (0 : Grid d) ∈ polySupport f)
    (hsupp : ∀ v ∈ polySupport f, gridToEuclidean v ∈ S ↔ v = 0) :
    IsExpansiveSubspace X S := by
  have hS_ne_top : S ≠ ⊤ := hS ▸ orthogonalHyperplane_ne_top hu
  obtain ⟨m, t, _, ht, hprod⟩ :=
    exists_prod_diffBinomialC_not_mem_subspace_of_periodizer hclosed hshift hfin hS_ne_top hf h0
      hsupp
  exact isExpansiveSubspace_of_prod_diffBinomialC_mem_annihilator hprod hu hS ht

/-! ### Corollary 1: Forced strong periodicity from directional periodizers -/

/-- If $X$ is a closed, translation-invariant, finite-alphabet set of integer configurations and
for every non-zero direction $\vec{u} \in \mathbb{R}^d$ there exists a periodizer
$f \in \mathrm{Per}(X)$ satisfying
$\mathrm{Supp}(f) \cap \langle \vec{u} \rangle^\perp = \{\vec{0}\}$, then $X$ is finite and every
$c \in X$ is strongly periodic. -/
theorem finite_and_stronglyPeriodic_of_periodizer_supp_inter_hyperplane_eq_zero
    {X : Set (IntConfig d)} (hclosed : IsClosed X)
    (hshift : ∀ t : Grid d, MapsTo (translate t) X X) (hfin : HasFiniteAlphabet X)
    (hinter : ∀ u : EuclideanSpace ℝ (Fin d), u ≠ 0 →
      ∃ f ∈ subshiftPeriodizerIdeal X, (0 : Grid d) ∈ polySupport f ∧
        ∀ v ∈ polySupport f, gridToEuclidean v ∈ orthogonalHyperplane u ↔ v = 0) :
    X.Finite ∧ ∀ c ∈ X, IsStronglyPeriodic c := by
  refine finite_of_isDeterministicInEveryDir hclosed hshift hfin fun u hu ↦ ?_
  obtain ⟨f, hf, h0, hsupp⟩ := hinter u hu
  obtain ⟨m, t, _, ht, hprod⟩ :=
    exists_prod_diffBinomialC_not_mem_subspace_of_periodizer hclosed hshift hfin
      (orthogonalHyperplane_ne_top hu) hf h0 hsupp
  refine isDeterministicInDir_of_prod_diffBinomialC_mem_periodizer
    (subshiftAnnihilatorIdeal_le_subshiftPeriodizerIdeal X hprod) hu fun i ↦ ?_
  have hi := ht i
  rwa [mem_orthogonalHyperplane_iff, real_inner_comm] at hi

/-- If $X$ is a closed, translation-invariant, finite-alphabet set of integer configurations and
for every non-zero $\vec{u} \in \mathbb{R}^d$ there exist $f \in \mathrm{Per}(X)$ and
$\vec{v} \in \mathrm{Supp}(f)$ such that
$\langle \vec{v}, \vec{u} \rangle \neq \langle \vec{v}', \vec{u} \rangle$ for all
$\vec{v}' \in \mathrm{Supp}(f) \setminus \{\vec{v}\}$, then $X$ is finite and thus contains only
strongly periodic configurations. -/
theorem finite_and_stronglyPeriodic_of_unique_inner_periodizer {X : Set (IntConfig d)}
    (hclosed : IsClosed X) (hshift : ∀ t : Grid d, MapsTo (translate t) X X)
    (hfin : HasFiniteAlphabet X)
    (huniq : ∀ u : EuclideanSpace ℝ (Fin d), u ≠ 0 →
      ∃ f ∈ subshiftPeriodizerIdeal X, ∃ v ∈ polySupport f,
        ∀ v' ∈ polySupport f, v' ≠ v →
          inner ℝ (gridToEuclidean v) u ≠ inner ℝ (gridToEuclidean v') u) :
    X.Finite ∧ ∀ c ∈ X, IsStronglyPeriodic c := by
  refine finite_and_stronglyPeriodic_of_periodizer_supp_inter_hyperplane_eq_zero hclosed hshift hfin
    fun u hu ↦ ?_
  obtain ⟨f, hf, v, hv, hv_uniq⟩ := huniq u hu
  refine ⟨uMonomialC d (-v) * f, (subshiftPeriodizerIdeal X).mul_mem_left _ hf, ?_, ?_⟩
  · rw [mem_polySupport_iff, coeff_uMonomialC_mul, zero_sub, neg_neg]
    exact mem_polySupport_iff.mp hv
  · intro w hw
    rw [mem_polySupport_iff, coeff_uMonomialC_mul, sub_neg_eq_add, ← mem_polySupport_iff] at hw
    refine ⟨fun hw_orth ↦ ?_, fun hw0 ↦ by simp [hw0]⟩
    rw [mem_orthogonalHyperplane_iff, real_inner_comm] at hw_orth
    by_contra hw_ne
    have hwv_ne : w + v ≠ v := by simpa using hw_ne
    have hinner : inner ℝ (gridToEuclidean v) u = inner ℝ (gridToEuclidean (w + v)) u := by
      rw [gridToEuclidean_add, inner_add_left, hw_orth, zero_add]
    exact hv_uniq (w + v) hw hwv_ne hinner

/-! ### Corollary 2: Bounding non-expansive hyperplanes by lower-dimensional subspaces -/

private lemma finrank_sup_span_singleton_of_notMem
    {S : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ S) :
    Module.finrank ℝ ↥(S ⊔ (ℝ ∙ x)) = Module.finrank ℝ S + 1 := by
  have hx0 : x ≠ 0 := fun h ↦ hx (h ▸ S.zero_mem)
  have hinf : S ⊓ (ℝ ∙ x) = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    rw [Submodule.mem_inf, Submodule.mem_span_singleton] at hy
    rcases hy with ⟨hyS, r, rfl⟩
    by_cases hr : r = 0
    · simp [hr]
    · have hmem := S.smul_mem r⁻¹ hyS
      rw [inv_smul_smul₀ hr] at hmem
      exact (hx hmem).elim
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq S (ℝ ∙ x)
  rw [hinf, finrank_bot, add_zero, finrank_span_singleton hx0] at hmod
  exact hmod

private lemma exists_superset_subspace_finrank_succ
    {S₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {k : ℕ} (hk : k < d)
    (hfinrank : Module.finrank ℝ S₀ = k) :
    ∃ S : Submodule ℝ (EuclideanSpace ℝ (Fin d)), S₀ ≤ S ∧ Module.finrank ℝ S = k + 1 := by
  have hne_top : S₀ ≠ ⊤ := by
    intro htop
    have htop_rank : Module.finrank ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) = d := by
      rw [finrank_top, finrank_euclideanSpace_fin]
    rw [htop, htop_rank] at hfinrank
    omega
  have hex : ∃ x : EuclideanSpace ℝ (Fin d), x ∉ S₀ := by
    by_contra! hall
    exact hne_top (eq_top_iff.mpr fun x _ ↦ hall x)
  rcases hex with ⟨x, hx⟩
  exact ⟨S₀ ⊔ (ℝ ∙ x), le_sup_left, by rw [finrank_sup_span_singleton_of_notMem hx, hfinrank]⟩

/-- Let $X$ be a closed, translation-invariant, finite-alphabet set of integer configurations and
$k + 2 \le d$. Suppose that for every $k$-dimensional linear subspace $S \subseteq \mathbb{R}^d$
there exists $f \in \mathrm{Per}(X)$ such that $\mathrm{Supp}(f) \cap S = \{\vec{0}\}$. Then there
exist finitely many $(k+1)$-dimensional linear subspaces $S_1, \dots, S_n \subseteq \mathbb{R}^d$
such that every non-expansive hyperplane $\langle \vec{u} \rangle^\perp$ ($\vec{u} \neq \vec{0}$)
contains some $S_i$ as a subspace. -/
theorem exists_finite_subspaces_containing_nonExpansive {X : Set (IntConfig d)}
    (hclosed : IsClosed X) (hshift : ∀ t : Grid d, MapsTo (translate t) X X)
    (hfin : HasFiniteAlphabet X) {k : ℕ} (hk : k + 2 ≤ d)
    (hper : ∀ S : Submodule ℝ (EuclideanSpace ℝ (Fin d)), Module.finrank ℝ S = k →
      ∃ f ∈ subshiftPeriodizerIdeal X, (0 : Grid d) ∈ polySupport f ∧
        ∀ v ∈ polySupport f, gridToEuclidean v ∈ S ↔ v = 0) :
    ∃ (n : ℕ) (S_list : Fin n → Submodule ℝ (EuclideanSpace ℝ (Fin d))),
      (∀ i : Fin n, Module.finrank ℝ (S_list i) = k + 1) ∧
        ∀ u : EuclideanSpace ℝ (Fin d), u ≠ 0 →
          ¬ IsExpansiveSubspace X (orthogonalHyperplane u) →
          ∃ i : Fin n, S_list i ≤ orthogonalHyperplane u := by
  classical
  induction k with
  | zero =>
    have hbot_ne_top : (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) ≠ ⊤ := by
      intro htop
      have h0 : Module.finrank ℝ (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) = 0 := finrank_bot _ _
      have hd : Module.finrank ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) = d := by
        rw [finrank_top, finrank_euclideanSpace_fin]
      rw [htop] at h0
      omega
    obtain ⟨f, hf, h0, hsupp⟩ := hper ⊥ (finrank_bot ℝ (EuclideanSpace ℝ (Fin d)))
    obtain ⟨m, t, _, ht, hprod⟩ :=
      exists_prod_diffBinomialC_not_mem_subspace_of_periodizer hclosed hshift hfin hbot_ne_top hf
        h0 hsupp
    refine ⟨m, fun i ↦ ℝ ∙ gridToEuclidean (t i), fun i ↦ ?_, fun u hu hnot_exp ↦ ?_⟩
    · have hti : gridToEuclidean (t i) ≠ 0 := by simpa using ht i
      exact finrank_span_singleton hti
    · by_contra! hall
      refine hnot_exp (isExpansiveSubspace_of_prod_diffBinomialC_mem_annihilator hprod hu rfl ?_)
      intro i
      rw [← Submodule.span_singleton_le_iff_mem]
      exact hall i
  | succ k ih =>
    have hper_k : ∀ S₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d)), Module.finrank ℝ S₀ = k →
        ∃ f ∈ subshiftPeriodizerIdeal X, (0 : Grid d) ∈ polySupport f ∧
          ∀ v ∈ polySupport f, gridToEuclidean v ∈ S₀ ↔ v = 0 := by
      intro S₀ hS₀
      obtain ⟨S, hS₀_le, hS_rank⟩ := exists_superset_subspace_finrank_succ (by omega) hS₀
      obtain ⟨f, hf, h0, hsupp⟩ := hper S hS_rank
      refine ⟨f, hf, h0, fun v hv ↦ ⟨fun hvS₀ ↦ (hsupp v hv).mp (hS₀_le hvS₀), fun hv0 ↦ ?_⟩⟩
      simp [hv0]
    obtain ⟨n, S_list, hrank, hcov⟩ := ih (by omega) hper_k
    have hstep : ∀ i : Fin n, ∃ (m : ℕ) (t : Fin m → Grid d),
        (∀ j : Fin m, gridToEuclidean (t j) ∉ S_list i) ∧
        (∏ j : Fin m, diffBinomialC d (t j)) ∈ subshiftAnnihilatorIdeal X := by
      intro i
      have hSi_ne_top : S_list i ≠ ⊤ := by
        intro htop
        have h1 := hrank i
        have h2 : Module.finrank ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) = d := by
          rw [finrank_top, finrank_euclideanSpace_fin]
        rw [htop] at h1
        omega
      obtain ⟨f, hf, h0, hsupp⟩ := hper (S_list i) (hrank i)
      obtain ⟨m, t, _, ht, hprod⟩ :=
        exists_prod_diffBinomialC_not_mem_subspace_of_periodizer hclosed hshift hfin hSi_ne_top hf
          h0 hsupp
      exact ⟨m, t, ht, hprod⟩
    choose m t ht hprod using hstep
    let Idx : Type := Σ i : Fin n, Fin (m i)
    let e : Idx ≃ Fin (Fintype.card Idx) := Fintype.equivFin Idx
    let S_list' : Fin (Fintype.card Idx) → Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
      fun l ↦ S_list (e.symm l).1 ⊔ (ℝ ∙ gridToEuclidean (t (e.symm l).1 (e.symm l).2))
    refine ⟨Fintype.card Idx, S_list', fun l ↦ ?_, fun u hu hnot_exp ↦ ?_⟩
    · dsimp [S_list']
      rw [finrank_sup_span_singleton_of_notMem (ht (e.symm l).1 (e.symm l).2), hrank]
    · obtain ⟨i, hi_le⟩ := hcov u hu hnot_exp
      have hj_ex : ∃ j : Fin (m i), gridToEuclidean (t i j) ∈ orthogonalHyperplane u := by
        by_contra! hall
        exact hnot_exp
          (isExpansiveSubspace_of_prod_diffBinomialC_mem_annihilator (hprod i) hu rfl hall)
      rcases hj_ex with ⟨j, hj_mem⟩
      refine ⟨e ⟨i, j⟩, ?_⟩
      dsimp [S_list']
      rw [Equiv.symm_apply_apply]
      refine sup_le hi_le ?_
      rwa [Submodule.span_singleton_le_iff_mem]

/-- For $d \ge 2$, if $X$ is a closed, translation-invariant, finite-alphabet set of integer
configurations and for every $(d-2)$-dimensional subspace $S \subseteq \mathbb{R}^d$ there exists
$f \in \mathrm{Per}(X)$ satisfying $\mathrm{Supp}(f) \cap S = \{\vec{0}\}$, then only finitely
many $(d-1)$-dimensional subspaces of $\mathbb{R}^d$ are non-expansive for $X$. -/
theorem finite_nonExpansive_hyperplanes_of_codim_two_periodizer {X : Set (IntConfig d)}
    (hclosed : IsClosed X) (hshift : ∀ t : Grid d, MapsTo (translate t) X X)
    (hfin : HasFiniteAlphabet X) (hd : 2 ≤ d)
    (hper : ∀ S : Submodule ℝ (EuclideanSpace ℝ (Fin d)), Module.finrank ℝ S = d - 2 →
      ∃ f ∈ subshiftPeriodizerIdeal X, (0 : Grid d) ∈ polySupport f ∧
        ∀ v ∈ polySupport f, gridToEuclidean v ∈ S ↔ v = 0) :
    { H : Submodule ℝ (EuclideanSpace ℝ (Fin d)) |
      (∃ u : EuclideanSpace ℝ (Fin d), u ≠ 0 ∧ H = orthogonalHyperplane u) ∧
        ¬ IsExpansiveSubspace X H }.Finite := by
  obtain ⟨n, S_list, hrank, hcov⟩ :=
    exists_finite_subspaces_containing_nonExpansive hclosed hshift hfin (k := d - 2) (by omega) hper
  refine (Set.finite_range S_list).subset ?_
  rintro H ⟨⟨u, hu, rfl⟩, hnot_exp⟩
  obtain ⟨i, hi_le⟩ := hcov u hu hnot_exp
  refine ⟨i, Submodule.eq_of_le_of_finrank_eq hi_le ?_⟩
  have horth : Module.finrank ℝ (ℝ ∙ u) + Module.finrank ℝ (orthogonalHyperplane u) = d := by
    have h := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ u)
    rwa [finrank_euclideanSpace_fin] at h
  have hspan : Module.finrank ℝ (ℝ ∙ u) = 1 := finrank_span_singleton hu
  have hi_rank := hrank i
  omega

end Papers.arxiv_2301_06868
