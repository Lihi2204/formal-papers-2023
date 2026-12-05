module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omer Angel, Jacob Richey, Yinon Spinka,
   Amir Yehudayoff, "Random walks on regular trees can not be slowed down", arXiv:2302.00760,
   https://arxiv.org/abs/2302.00760, DOI: https://doi.org/10.1214/24-ejp1109. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_00760/README.md.
-/

public import Papers.arxiv_2302_00760.SimpleWalk
public import Papers.arxiv_2302_00760.LazyWalkTwoLaw

/-!
# Section 1.2 Remark: Failure of Simple-Walk Bounds for `d = 2`

Formalizes the Section 1.2 remark (`permuted-RW-20.tex`, lines
226–228) showing that the $d > 2$ hypothesis in `\label{thm:simple}` (`thm_simple`) is essential:
when $d = 2$ ($\mathbb{T}_2 \cong \mathbb{Z}$), taking $\pi_t = \mathrm{id}$ for $t \neq 2T$
and choosing $\pi_{2T}$ to send every even integer in $[-2T, 2T]$ to $[-T, T]$ yields
$\mathbb{E}|Z_{2T}| = \frac{1}{2}\mathbb{E}|S_{2T}|$, refuting $|Z_t| + 2 \succeq_{\mathrm{st}}
|S_t|$ for all $T \ge 3$ and refuting $\mathbb{E}|Z_t| \ge \mathbb{E}|S_t| - 2$ at $2T = 50$.

## Main declarations

* `Papers.arxiv_2302_00760.exists_perm_halving_even_interval`: permutation of $\mathbb{Z}$
  sending $2k \mapsto k$ for all $k \in [-T, T]$.
* `Papers.arxiv_2302_00760.simpleWalk_two_moments`: support, parity, $\mathbb{E}[Z_t^2] = t$,
  and $\mathbb{E}[Z_t^4] \le 3t^2$ for the standard simple random walk on $\mathbb{T}_2 \cong
  \mathbb{Z}$.
* `Papers.arxiv_2302_00760.simpleWalk_two_half_expected_dist_remark`: full Section 1.2
  $d = 2$ counterexample remark.

## Source correspondence

* `permuted-RW-20.tex` Section 1.2 (lines 226–228).

## Formalization Notes

None.
-/

public section

open scoped ENNReal BigOperators ProbabilityTheory
open Filter Finset MeasureTheory ProbabilityTheory SimpleGraph

namespace Papers.arxiv_2302_00760

section SimpleWalkTwoRemark

/-- Positivity of vertex degree in the 2-regular tree `regularTreeGraph 2`. -/
theorem deg_pos_regularTreeTwo (v : RegularTreeVertex 2) :
    0 < (regularTreeGraph 2).degree v := by
  rw [isRegularOfDegree_regularTreeGraph 2 v]; omega

/-- For every `T : ℕ`, there exists a permutation of `ℤ` mapping every even integer `2 * k`
with `k ∈ [-T, T]` to `k`. -/
theorem exists_perm_halving_even_interval (T : ℕ) :
    ∃ σ : Equiv.Perm ℤ, ∀ k : ℤ, -(T : ℤ) ≤ k → k ≤ (T : ℤ) → σ (2 * k) = k := by
  classical
  let U : Finset ℤ := Finset.Icc (-2 * (T : ℤ)) (2 * (T : ℤ))
  let B : Finset ℤ := Finset.Icc (-(T : ℤ)) (T : ℤ)
  let A : Finset ℤ := B.image (2 * ·)
  have hAU : A ⊆ U := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    rw [Finset.mem_Icc] at hk ⊢
    omega
  have hBU : B ⊆ U := by
    intro x hx
    rw [Finset.mem_Icc] at hx ⊢
    omega
  have hAB_card : A.card = B.card := Finset.card_image_of_injective B (fun a b hab ↦ by omega)
  have hsdiff_card : (U \ A).card = (U \ B).card := by
    have h1 := Finset.card_sdiff_add_card_inter U A
    have h2 := Finset.card_sdiff_add_card_inter U B
    rw [Finset.inter_eq_right.mpr hAU, hAB_card] at h1
    rw [Finset.inter_eq_right.mpr hBU] at h2
    omega
  let eRest : ↥(U \ A) ≃ ↥(U \ B) := Finset.equivOfCardEq hsdiff_card
  let toF : ↥U → ↥U := fun x ↦
    if hx : x.1 ∈ A then
      ⟨x.1 / 2, hBU (by
        rw [Finset.mem_image] at hx
        obtain ⟨k, hk, hkx⟩ := hx
        have hk2 : x.1 / 2 = k := by omega
        rwa [hk2])⟩
    else
      ⟨(eRest ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩).1,
        (Finset.mem_sdiff.mp (eRest ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩).2).1⟩
  let invF : ↥U → ↥U := fun y ↦
    if hy : y.1 ∈ B then ⟨2 * y.1, hAU (Finset.mem_image_of_mem _ hy)⟩
    else ⟨(eRest.symm ⟨y.1, Finset.mem_sdiff.mpr ⟨y.2, hy⟩⟩).1,
      (Finset.mem_sdiff.mp (eRest.symm ⟨y.1, Finset.mem_sdiff.mpr ⟨y.2, hy⟩⟩).2).1⟩
  have hleft : Function.LeftInverse invF toF := fun x ↦ by
    apply Subtype.ext
    dsimp only [toF, invF]
    by_cases hx : x.1 ∈ A
    · obtain ⟨k, hk, hkx⟩ := Finset.mem_image.mp hx
      have hk2 : x.1 / 2 = k := by omega
      have hmemB : x.1 / 2 ∈ B := hk2 ▸ hk
      simp only [hx, ↓reduceDIte, hmemB]; omega
    · have hy_nmem : (eRest ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩).1 ∉ B :=
        (Finset.mem_sdiff.mp (eRest ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩).2).2
      simp only [hx, ↓reduceDIte, hy_nmem]
      exact congrArg Subtype.val (eRest.symm_apply_apply ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩)
  have hright : Function.RightInverse invF toF := fun y ↦ by
    apply Subtype.ext
    dsimp only [toF, invF]
    by_cases hy : y.1 ∈ B
    · have hmemA : 2 * y.1 ∈ A := Finset.mem_image_of_mem _ hy
      simp only [hy, ↓reduceDIte, hmemA]; omega
    · have hx_nmem : (eRest.symm ⟨y.1, Finset.mem_sdiff.mpr ⟨y.2, hy⟩⟩).1 ∉ A :=
        (Finset.mem_sdiff.mp (eRest.symm ⟨y.1, Finset.mem_sdiff.mpr ⟨y.2, hy⟩⟩).2).2
      simp only [hy, ↓reduceDIte, hx_nmem]
      exact congrArg Subtype.val (eRest.apply_symm_apply ⟨y.1, Finset.mem_sdiff.mpr ⟨y.2, hy⟩⟩)
  let eU : Equiv.Perm (↥U) := ⟨toF, invF, hleft, hright⟩
  refine ⟨Equiv.Perm.extendDomain eU (Equiv.refl (↥U)), fun k hk1 hk2 ↦ ?_⟩
  have hkB : k ∈ B := Finset.mem_Icc.mpr ⟨hk1, hk2⟩
  have h2kA : 2 * k ∈ A := Finset.mem_image_of_mem _ hkB
  have h2kU : 2 * k ∈ U := hAU h2kA
  have happ := Equiv.Perm.extendDomain_apply_image eU (Equiv.refl (↥U)) ⟨2 * k, h2kU⟩
  simp only [Equiv.refl_apply] at happ
  change Equiv.Perm.extendDomain eU (Equiv.refl (↥U)) (2 * k) = k
  rw [happ]
  dsimp only [eU, Equiv.coe_fn_mk, toF]
  simp only [h2kA, ↓reduceDIte]
  omega

private lemma permutePMF_refl' {V : Type*} (p : PMF V) : permutePMF (Equiv.refl V) p = p := by
  ext v; rw [permutePMF_apply]; rfl

private noncomputable def simpleBall2 (t : ℕ) : Finset (RegularTreeVertex 2) :=
  (Finset.Icc (-(t : ℤ)) t).image regularTreeTwoIsoIntLine.symm

private noncomputable def simpleDist2 (t : ℕ) : PMF (RegularTreeVertex 2) :=
  permutedDist (simpleStep (regularTreeGraph 2) deg_pos_regularTreeTwo)
    (fun _ ↦ Equiv.refl (RegularTreeVertex 2)) (regularTreeRoot 2) t

private lemma regularTreeTwo_adj_iff_translate (u v : RegularTreeVertex 2) :
    (regularTreeGraph 2).Adj u v ↔ u = treeTwoTranslate (-1) v ∨ u = treeTwoTranslate 1 v := by
  rw [← regularTreeTwoIsoIntLine.map_rel_iff, intLineGraph_adj_iff_eq_add_or_sub]
  simp only [← EquivLike.apply_eq_iff_eq regularTreeTwoIsoIntLine,
    regularTreeTwoIsoIntLine_treeTwoTranslate]
  omega

private lemma simpleDist2_succ (t : ℕ) (v : RegularTreeVertex 2) :
    simpleDist2 (t + 1) v =
      (2 : ℝ≥0∞)⁻¹ * (simpleDist2 t (treeTwoTranslate (-1) v) +
        simpleDist2 t (treeTwoTranslate 1 v)) := by
  classical
  dsimp only [simpleDist2]
  rw [permutedDist_succ, permutePMF_refl', stepDist_apply]
  have hne : treeTwoTranslate (-1) v ≠ treeTwoTranslate 1 v := fun h ↦ by
    have := congrArg regularTreeTwoIsoIntLine h
    simp only [regularTreeTwoIsoIntLine_treeTwoTranslate] at this; omega
  have hsum : ∑' u : RegularTreeVertex 2,
      simpleDist2 t u * simpleStep (regularTreeGraph 2) deg_pos_regularTreeTwo u v =
      ∑ u ∈ ({treeTwoTranslate (-1) v, treeTwoTranslate 1 v} : Finset (RegularTreeVertex 2)),
        simpleDist2 t u * simpleStep (regularTreeGraph 2) deg_pos_regularTreeTwo u v := by
    refine tsum_eq_sum fun u hu ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
    have hna : ¬ (regularTreeGraph 2).Adj u v := by
      rw [regularTreeTwo_adj_iff_translate]; tauto
    rw [simpleStep_apply_adj, ite_eq_right_iff.mpr fun h ↦ absurd h hna, mul_zero]
  change ∑' u, simpleDist2 t u * simpleStep (regularTreeGraph 2) deg_pos_regularTreeTwo u v = _
  rw [hsum, Finset.sum_pair hne]
  have hadj1 : (regularTreeGraph 2).Adj (treeTwoTranslate (-1) v) v :=
    (regularTreeTwo_adj_iff_translate _ v).mpr (Or.inl rfl)
  have hadj2 : (regularTreeGraph 2).Adj (treeTwoTranslate 1 v) v :=
    (regularTreeTwo_adj_iff_translate _ v).mpr (Or.inr rfl)
  rw [simpleStep_apply_adj, ite_eq_left_iff.mpr fun h ↦ absurd hadj1 h,
    simpleStep_apply_adj, ite_eq_left_iff.mpr fun h ↦ absurd hadj2 h,
    isRegularOfDegree_regularTreeGraph 2, isRegularOfDegree_regularTreeGraph 2]
  dsimp only [simpleDist2]
  simp only [Nat.cast_ofNat]
  ring

private lemma simpleDist2_support_and_parity (t : ℕ) :
    ∀ v : RegularTreeVertex 2, simpleDist2 t v ≠ 0 →
      -(t : ℤ) ≤ regularTreeTwoIsoIntLine v ∧ regularTreeTwoIsoIntLine v ≤ t ∧
        regularTreeTwoIsoIntLine v % 2 = (t : ℤ) % 2 := by
  induction t with
  | zero =>
    intro v hv
    dsimp only [simpleDist2] at hv
    rw [permutedDist_zero, PMF.pure_apply] at hv
    split_ifs at hv with h
    · subst h
      change -(0 : ℤ) ≤ regularTreeTwoIsoIntLine (regularTreeRoot 2) ∧ _
      rw [regularTreeTwoIsoIntLine_root]
      omega
    · exact absurd rfl hv
  | succ t ih =>
    intro v hv
    rw [simpleDist2_succ] at hv
    have hne : simpleDist2 t (treeTwoTranslate (-1) v) ≠ 0 ∨
        simpleDist2 t (treeTwoTranslate 1 v) ≠ 0 := by
      by_contra h; push Not at h; exact hv (by simp [h.1, h.2])
    rcases hne with h1 | h2
    · have ih1 := ih _ h1
      simp only [regularTreeTwoIsoIntLine_treeTwoTranslate] at ih1
      omega
    · have ih2 := ih _ h2
      simp only [regularTreeTwoIsoIntLine_treeTwoTranslate] at ih2
      omega

private lemma notMem_simpleBall2_eq_zero (t : ℕ) {v : RegularTreeVertex 2}
    (hv : v ∉ simpleBall2 t) : simpleDist2 t v = 0 := by
  by_contra hne
  have hsp := simpleDist2_support_and_parity t v hne
  apply hv
  rw [simpleBall2, Finset.mem_image]
  exact ⟨regularTreeTwoIsoIntLine v, Finset.mem_Icc.mpr ⟨hsp.1, hsp.2.1⟩,
    regularTreeTwoIsoIntLine.symm_apply_apply v⟩

private lemma simpleDist2_sum_expectation_step (t : ℕ) (g : ℤ → ℝ) :
    ∑ v ∈ simpleBall2 (t + 1), (simpleDist2 (t + 1) v).toReal * g (regularTreeTwoIsoIntLine v) =
      ∑ u ∈ simpleBall2 t, (simpleDist2 t u).toReal *
        ((g (regularTreeTwoIsoIntLine u + 1) + g (regularTreeTwoIsoIntLine u - 1)) / 2) := by
  have hstep_toReal : ∀ v : RegularTreeVertex 2,
      (simpleDist2 (t + 1) v).toReal =
        (1 / 2 : ℝ) * (simpleDist2 t (treeTwoTranslate (-1) v)).toReal +
          (1 / 2 : ℝ) * (simpleDist2 t (treeTwoTranslate 1 v)).toReal := fun v ↦ by
    rw [simpleDist2_succ, ENNReal.toReal_mul,
      ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
    norm_num [mul_add]
  have hterm : ∀ v ∈ simpleBall2 (t + 1),
      (simpleDist2 (t + 1) v).toReal * g (regularTreeTwoIsoIntLine v) =
        (1 / 2 : ℝ) * ((simpleDist2 t (treeTwoTranslate (-1) v)).toReal *
          g (regularTreeTwoIsoIntLine v)) +
        (1 / 2 : ℝ) * ((simpleDist2 t (treeTwoTranslate 1 v)).toReal *
          g (regularTreeTwoIsoIntLine v)) := fun v _ ↦ by
    rw [hstep_toReal v]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hshift1 : ∑ v ∈ simpleBall2 (t + 1),
      (simpleDist2 t (treeTwoTranslate (-1) v)).toReal * g (regularTreeTwoIsoIntLine v) =
      ∑ u ∈ simpleBall2 t, (simpleDist2 t u).toReal * g (regularTreeTwoIsoIntLine u + 1) := by
    have him : (simpleBall2 t).image (treeTwoTranslate 1) ⊆ simpleBall2 (t + 1) := by
      intro v hv
      rw [Finset.mem_image] at hv; obtain ⟨u, hu, rfl⟩ := hv
      rw [simpleBall2, Finset.mem_image] at hu ⊢
      obtain ⟨k, hk, rfl⟩ := hu
      rw [Finset.mem_Icc] at hk
      refine ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      apply regularTreeTwoIsoIntLine.injective
      simp only [regularTreeTwoIsoIntLine_treeTwoTranslate, regularTreeTwoIsoIntLine_apply_symm]
    rw [← Finset.sum_subset him (fun v _ hv_not ↦ by
      have hn : treeTwoTranslate (-1) v ∉ simpleBall2 t := fun hmem ↦ hv_not <| by
        rw [Finset.mem_image]
        exact ⟨treeTwoTranslate (-1) v, hmem, by simp [treeTwoTranslate_add]⟩
      rw [notMem_simpleBall2_eq_zero t hn, ENNReal.toReal_zero, zero_mul])]
    rw [Finset.sum_image (fun a _ b _ h ↦ (treeTwoTranslate 1).injective h)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [treeTwoTranslate_add]
    simp only [add_neg_cancel, treeTwoTranslate_zero, Equiv.refl_apply,
      regularTreeTwoIsoIntLine_treeTwoTranslate]
  have hshift2 : ∑ v ∈ simpleBall2 (t + 1),
      (simpleDist2 t (treeTwoTranslate 1 v)).toReal * g (regularTreeTwoIsoIntLine v) =
      ∑ u ∈ simpleBall2 t, (simpleDist2 t u).toReal * g (regularTreeTwoIsoIntLine u - 1) := by
    have him : (simpleBall2 t).image (treeTwoTranslate (-1)) ⊆ simpleBall2 (t + 1) := by
      intro v hv
      rw [Finset.mem_image] at hv; obtain ⟨u, hu, rfl⟩ := hv
      rw [simpleBall2, Finset.mem_image] at hu ⊢
      obtain ⟨k, hk, rfl⟩ := hu
      rw [Finset.mem_Icc] at hk
      refine ⟨k - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      apply regularTreeTwoIsoIntLine.injective
      simp only [regularTreeTwoIsoIntLine_treeTwoTranslate, regularTreeTwoIsoIntLine_apply_symm]
      ring
    rw [← Finset.sum_subset him (fun v _ hv_not ↦ by
      have hn : treeTwoTranslate 1 v ∉ simpleBall2 t := fun hmem ↦ hv_not <| by
        rw [Finset.mem_image]
        exact ⟨treeTwoTranslate 1 v, hmem, by simp [treeTwoTranslate_add]⟩
      rw [notMem_simpleBall2_eq_zero t hn, ENNReal.toReal_zero, zero_mul])]
    rw [Finset.sum_image (fun a _ b _ h ↦ (treeTwoTranslate (-1)).injective h)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [treeTwoTranslate_add]
    simp only [neg_add_cancel, treeTwoTranslate_zero, Equiv.refl_apply,
      regularTreeTwoIsoIntLine_treeTwoTranslate, sub_eq_add_neg]
  rw [hshift1, hshift2, ← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ by ring

private lemma simpleDist2_sum_one (t : ℕ) :
    ∑ v ∈ simpleBall2 t, (simpleDist2 t v).toReal = 1 := by
  have hts : ∑' v : RegularTreeVertex 2, (simpleDist2 t v).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq (simpleDist2 t).apply_ne_top, (simpleDist2 t).tsum_coe,
      ENNReal.toReal_one]
  rw [← hts]
  exact (tsum_eq_sum (s := simpleBall2 t) fun v hv ↦ by
    rw [notMem_simpleBall2_eq_zero t hv, ENNReal.toReal_zero]).symm

private lemma simpleDist2_second_moment (t : ℕ) :
    ∑ v ∈ simpleBall2 t, (simpleDist2 t v).toReal * (regularTreeTwoIsoIntLine v : ℝ) ^ 2 =
      (t : ℝ) := by
  induction t with
  | zero =>
    have hb0 : simpleBall2 0 = {regularTreeRoot 2} := by
      ext v
      simp only [simpleBall2, Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.image_singleton,
        regularTreeTwoIsoIntLine_symm_zero, Finset.mem_singleton]
    rw [hb0, Finset.sum_singleton, regularTreeTwoIsoIntLine_root]; norm_num
  | succ t ih =>
    rw [simpleDist2_sum_expectation_step t (fun x : ℤ ↦ (x : ℝ) ^ 2)]
    have hcongr' : ∑ u ∈ simpleBall2 t, (simpleDist2 t u).toReal *
        ((((regularTreeTwoIsoIntLine u + 1 : ℤ) : ℝ) ^ 2 +
          ((regularTreeTwoIsoIntLine u - 1 : ℤ) : ℝ) ^ 2) / 2) =
        ∑ u ∈ simpleBall2 t, ((simpleDist2 t u).toReal * (regularTreeTwoIsoIntLine u : ℝ) ^ 2 +
          (simpleDist2 t u).toReal) := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      push_cast; ring
    rw [hcongr', Finset.sum_add_distrib, ih, simpleDist2_sum_one t]
    push_cast; ring

/-- Support, parity, and exact second/fourth moment bounds for the simple random walk on
$\mathbb{T}_2 \cong \mathbb{Z}$ (`permuted-RW-20.tex`, Section 1.2 remark). -/
theorem simpleWalk_two_moments (t : ℕ) :
    (∀ v : RegularTreeVertex 2,
      permutedDist (simpleStep (regularTreeGraph 2) deg_pos_regularTreeTwo)
        (fun _ ↦ Equiv.refl (RegularTreeVertex 2)) (regularTreeRoot 2) t v ≠ 0 →
      -(t : ℤ) ≤ regularTreeTwoIsoIntLine v ∧ regularTreeTwoIsoIntLine v ≤ t ∧
        regularTreeTwoIsoIntLine v % 2 = (t : ℤ) % 2) ∧
    (∑ v ∈ (Finset.Icc (-(t : ℤ)) t).image regularTreeTwoIsoIntLine.symm,
      (permutedDist (simpleStep (regularTreeGraph 2) deg_pos_regularTreeTwo)
        (fun _ ↦ Equiv.refl (RegularTreeVertex 2)) (regularTreeRoot 2) t v).toReal *
        (regularTreeTwoIsoIntLine v : ℝ) ^ 2 = (t : ℝ)) ∧
    (∑ v ∈ (Finset.Icc (-(t : ℤ)) t).image regularTreeTwoIsoIntLine.symm,
      (permutedDist (simpleStep (regularTreeGraph 2) deg_pos_regularTreeTwo)
        (fun _ ↦ Equiv.refl (RegularTreeVertex 2)) (regularTreeRoot 2) t v).toReal *
        (regularTreeTwoIsoIntLine v : ℝ) ^ 4 ≤ 3 * (t : ℝ) ^ 2) := by
  refine ⟨simpleDist2_support_and_parity t, simpleDist2_second_moment t, ?_⟩
  induction t with
  | zero =>
    change ∑ v ∈ simpleBall2 0, (simpleDist2 0 v).toReal * (regularTreeTwoIsoIntLine v : ℝ) ^ 4 ≤
      3 * ((0 : ℕ) : ℝ) ^ 2
    have hb0 : simpleBall2 0 = {regularTreeRoot 2} := by
      ext v
      simp only [simpleBall2, Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.image_singleton,
        regularTreeTwoIsoIntLine_symm_zero, Finset.mem_singleton]
    rw [hb0, Finset.sum_singleton, regularTreeTwoIsoIntLine_root]; norm_num
  | succ t ih =>
    change ∑ v ∈ simpleBall2 (t + 1),
      (simpleDist2 (t + 1) v).toReal * (regularTreeTwoIsoIntLine v : ℝ) ^ 4 ≤
      3 * ((t + 1 : ℕ) : ℝ) ^ 2
    change ∑ u ∈ simpleBall2 t, (simpleDist2 t u).toReal * (regularTreeTwoIsoIntLine u : ℝ) ^ 4 ≤
      3 * (t : ℝ) ^ 2 at ih
    rw [simpleDist2_sum_expectation_step t (fun x : ℤ ↦ (x : ℝ) ^ 4)]
    have hsq := simpleDist2_second_moment t
    have hcongr4 : ∑ u ∈ simpleBall2 t, (simpleDist2 t u).toReal *
        ((((regularTreeTwoIsoIntLine u + 1 : ℤ) : ℝ) ^ 4 +
          ((regularTreeTwoIsoIntLine u - 1 : ℤ) : ℝ) ^ 4) / 2) =
        ∑ u ∈ simpleBall2 t,
          ((simpleDist2 t u).toReal * (regularTreeTwoIsoIntLine u : ℝ) ^ 4 +
            6 * ((simpleDist2 t u).toReal * (regularTreeTwoIsoIntLine u : ℝ) ^ 2) +
            (simpleDist2 t u).toReal) := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      push_cast; ring
    rw [hcongr4, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      hsq, simpleDist2_sum_one t]
    push_cast; linarith

private lemma simpleDist2_extreme_pos (t : ℕ) :
    0 < simpleDist2 t (regularTreeTwoIsoIntLine.symm t) := by
  induction t with
  | zero =>
    dsimp only [simpleDist2]
    rw [Nat.cast_zero, regularTreeTwoIsoIntLine_symm_zero, permutedDist_zero, PMF.pure_apply]
    simp only [↓reduceIte]
    exact zero_lt_one
  | succ t ih =>
    rw [simpleDist2_succ]
    have htr : treeTwoTranslate (-1) (regularTreeTwoIsoIntLine.symm ((t + 1 : ℕ) : ℤ)) =
        regularTreeTwoIsoIntLine.symm t := by
      apply regularTreeTwoIsoIntLine.injective
      simp only [regularTreeTwoIsoIntLine_treeTwoTranslate, regularTreeTwoIsoIntLine_apply_symm]
      omega
    rw [htr]
    exact ENNReal.mul_pos (by norm_num) (lt_of_lt_of_le ih (le_self_add)).ne'

private lemma cast_natAbs_eq_abs (z : ℤ) : (z.natAbs : ℝ) = |(z : ℝ)| := by
  simp [Int.cast_abs]

/-- **Section 1.2 Remark for `d = 2`** (`permuted-RW-20.tex`, lines 226–228):
for $d = 2$, taking $\pi_t = \mathrm{id}$ for $t \neq 2T$ and $\pi_{2T}$ mapping every even
integer in $[-2T, 2T]$ to $[-T, T]$ gives:
1. $\mathbb{E}|Z_{2T}| = \frac{1}{2}\mathbb{E}|S_{2T}|$ for every $T \in \mathbb{N}$;
2. $\neg(|Z_{2T}| + 2 \succeq_{\mathrm{st}} |S_{2T}|)$ for every $T \ge 3$;
3. at $2T = 50$, $\mathbb{E}|Z_{50}| < \mathbb{E}|S_{50}| - 2$, so the $\mathbb{E}|Z_t| \ge
   \mathbb{E}|S_t| - 2$ bound of `thm_simple` also fails for $d = 2$. -/
theorem simpleWalk_two_half_expected_dist_remark :
    (∀ T : ℕ, ∃ π : ℕ → Equiv.Perm (RegularTreeVertex 2),
      (∀ t : ℕ, t ≠ 2 * T → π t = Equiv.refl (RegularTreeVertex 2)) ∧
      (∫ z, ((regularTreeGraph 2).dist (regularTreeRoot 2) (z (2 * T)) : ℝ)
          ∂permutedSimpleWalkMeasure (regularTreeGraph 2) deg_pos_regularTreeTwo π
            (regularTreeRoot 2) =
        (1 / 2 : ℝ) *
          ∫ s, ((regularTreeGraph 2).dist (regularTreeRoot 2) (s (2 * T)) : ℝ)
            ∂simpleWalkMeasure (regularTreeGraph 2) deg_pos_regularTreeTwo
              (regularTreeRoot 2)) ∧
      (3 ≤ T → ¬ ProbabilityTheory.IsStochasticallyDominated
        ((simpleWalkMeasure (regularTreeGraph 2) deg_pos_regularTreeTwo (regularTreeRoot 2)).map
          (fun s ↦ (regularTreeGraph 2).dist (regularTreeRoot 2) (s (2 * T))))
        ((permutedSimpleWalkMeasure (regularTreeGraph 2) deg_pos_regularTreeTwo π
          (regularTreeRoot 2)).map (fun z ↦ (regularTreeGraph 2).dist (regularTreeRoot 2)
            (z (2 * T)) + 2)))) ∧
    (∃ π : ℕ → Equiv.Perm (RegularTreeVertex 2),
      ∫ z, ((regularTreeGraph 2).dist (regularTreeRoot 2) (z 50) : ℝ)
          ∂permutedSimpleWalkMeasure (regularTreeGraph 2) deg_pos_regularTreeTwo π
            (regularTreeRoot 2) <
        ∫ s, ((regularTreeGraph 2).dist (regularTreeRoot 2) (s 50) : ℝ)
          ∂simpleWalkMeasure (regularTreeGraph 2) deg_pos_regularTreeTwo
            (regularTreeRoot 2) - 2) := by
  have hhalf : ∀ T : ℕ, ∃ π : ℕ → Equiv.Perm (RegularTreeVertex 2),
      (∀ t : ℕ, t ≠ 2 * T → π t = Equiv.refl (RegularTreeVertex 2)) ∧
      (∫ z, ((regularTreeGraph 2).dist (regularTreeRoot 2) (z (2 * T)) : ℝ)
          ∂permutedSimpleWalkMeasure (regularTreeGraph 2) deg_pos_regularTreeTwo π
            (regularTreeRoot 2) =
        (1 / 2 : ℝ) *
          ∫ s, ((regularTreeGraph 2).dist (regularTreeRoot 2) (s (2 * T)) : ℝ)
            ∂simpleWalkMeasure (regularTreeGraph 2) deg_pos_regularTreeTwo
              (regularTreeRoot 2)) ∧
      (3 ≤ T → ¬ ProbabilityTheory.IsStochasticallyDominated
        ((simpleWalkMeasure (regularTreeGraph 2) deg_pos_regularTreeTwo (regularTreeRoot 2)).map
          (fun s ↦ (regularTreeGraph 2).dist (regularTreeRoot 2) (s (2 * T))))
        ((permutedSimpleWalkMeasure (regularTreeGraph 2) deg_pos_regularTreeTwo π
          (regularTreeRoot 2)).map (fun z ↦ (regularTreeGraph 2).dist (regularTreeRoot 2)
            (z (2 * T)) + 2))) := by
    intro T
    obtain ⟨σ, hσ⟩ := exists_perm_halving_even_interval T
    let σV : Equiv.Perm (RegularTreeVertex 2) :=
      regularTreeTwoIsoIntLine.toEquiv.trans (σ.trans regularTreeTwoIsoIntLine.symm.toEquiv)
    let π : ℕ → Equiv.Perm (RegularTreeVertex 2) :=
      fun t ↦ if t = 2 * T then σV else Equiv.refl (RegularTreeVertex 2)
    have hπ_ne : ∀ t : ℕ, t ≠ 2 * T → π t = Equiv.refl (RegularTreeVertex 2) := fun t ht ↦ by
      simp [π, ht]
    have hprefix : ∀ t < 2 * T,
        permutedDist (simpleStep (regularTreeGraph 2) deg_pos_regularTreeTwo) π
          (regularTreeRoot 2) t = simpleDist2 t := fun t ht ↦ by
      induction t with
      | zero =>
        dsimp only [simpleDist2]
        rw [permutedDist_zero, permutedDist_zero]
      | succ t ih =>
        dsimp only [simpleDist2]
        rw [permutedDist_succ, permutedDist_succ, hπ_ne (t + 1) (by omega),
          permutePMF_refl', permutePMF_refl']
        exact congrArg (stepDist _) (ih (by omega))
    let p2T := simpleDist2 (2 * T)
    let q2T := permutedDist (simpleStep (regularTreeGraph 2) deg_pos_regularTreeTwo) π
      (regularTreeRoot 2) (2 * T)
    have hq_eq : q2T = if T = 0 then p2T else permutePMF σV p2T := by
      rcases Nat.eq_zero_or_pos T with rfl | hTpos
      · simp only [↓reduceIte]
        dsimp only [q2T, p2T, simpleDist2]
        rw [Nat.mul_zero, permutedDist_zero, permutedDist_zero]
      · have hne0 : 2 * T ≠ 0 := by omega
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hne0
        simp only [hTpos.ne', ↓reduceIte]
        dsimp only [q2T, p2T, simpleDist2]
        rw [hm, permutedDist_succ, permutedDist_succ, permutePMF_refl',
          show π (m + 1) = σV from by simp [π, hm]]
        exact congrArg (permutePMF σV) (congrArg (stepDist _) (hprefix m (by omega)))
    have hfin : ∀ v : RegularTreeVertex 2,
        ∃ S : Finset (RegularTreeVertex 2), ∀ w ∉ S,
          simpleStep (regularTreeGraph 2) deg_pos_regularTreeTwo v w = 0 := fun v ↦
      ⟨openNhd (regularTreeGraph 2) v, fun w hw ↦ by
        rw [simpleStep_apply]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hw⟩
    obtain ⟨Sq, hSq⟩ := exists_finset_support_permutedDist hfin π (regularTreeRoot 2) (2 * T)
    let S : Finset (RegularTreeVertex 2) := simpleBall2 (2 * T) ∪ Sq
    have hpS : ∀ v ∉ S, p2T v = 0 := fun v hv ↦
      notMem_simpleBall2_eq_zero (2 * T) fun h ↦ hv (Finset.mem_union_left _ h)
    have hqS : ∀ v ∉ S, q2T v = 0 := fun v hv ↦
      hSq v fun h ↦ hv (Finset.mem_union_right _ h)
    have hint_eq : ∀ (μ : Measure (ℕ → RegularTreeVertex 2)) (r : PMF (RegularTreeVertex 2)),
        μ.map (fun x : ℕ → RegularTreeVertex 2 ↦ x (2 * T)) = r.toMeasure →
        (∀ v ∉ S, r v = 0) →
        ∫ x, ((regularTreeGraph 2).dist (regularTreeRoot 2) (x (2 * T)) : ℝ) ∂μ =
          ∑ v ∈ S, (r v).toReal * ((regularTreeGraph 2).dist (regularTreeRoot 2) v : ℝ) :=
      fun μ r hlaw hrS ↦ by
        have hm : Measurable (fun x : ℕ → RegularTreeVertex 2 ↦ x (2 * T)) :=
          measurable_pi_apply (2 * T)
        have hf : Measurable (fun v : RegularTreeVertex 2 ↦
            ((regularTreeGraph 2).dist (regularTreeRoot 2) v : ℝ)) := Measurable.of_discrete
        have hint := integrable_dist_of_finite_support (regularTreeGraph 2) (regularTreeRoot 2) r
          ⟨S, hrS⟩
        rw [← integral_map hm.aemeasurable hf.aestronglyMeasurable, hlaw,
          integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ Nat.cast_nonneg _)
            hf.aestronglyMeasurable, lintegral_countable']
        simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
          ENNReal.ofReal_natCast]
        rw [tsum_eq_sum (s := S) fun v hv ↦ by simp [hrS v hv],
          ENNReal.toReal_sum fun v _ ↦
            ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (r.apply_ne_top v)]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, mul_comm]
    have hZ_sum : ∑ v ∈ S, (q2T v).toReal *
          ((regularTreeGraph 2).dist (regularTreeRoot 2) v : ℝ) =
        (1 / 2 : ℝ) * ∑ v ∈ S, (p2T v).toReal *
          ((regularTreeGraph 2).dist (regularTreeRoot 2) v : ℝ) := by
      rcases Nat.eq_zero_or_pos T with rfl | hTpos
      · have hq0 : q2T = p2T := by simp [hq_eq]
        have hp_zero : ∀ v ∈ S, (p2T v).toReal *
            ((regularTreeGraph 2).dist (regularTreeRoot 2) v : ℝ) = 0 := fun v _ ↦ by
          by_cases hrv : v = regularTreeRoot 2
          · subst hrv; rw [(regularTreeGraph 2).dist_self, Nat.cast_zero, mul_zero]
          · have h0 : p2T v = 0 := by
              dsimp only [p2T, simpleDist2]
              rw [Nat.mul_zero, permutedDist_zero, PMF.pure_apply]
              split_ifs
              rfl
            rw [h0, ENNReal.toReal_zero, zero_mul]
        rw [hq0, Finset.sum_eq_zero hp_zero, mul_zero]
      · have hq_perm : q2T = permutePMF σV p2T := by rw [hq_eq]; simp [hTpos.ne']
        have hts_q : ∑ v ∈ S, (q2T v).toReal *
            ((regularTreeGraph 2).dist (regularTreeRoot 2) v : ℝ) =
            ∑' v : RegularTreeVertex 2, (q2T v).toReal *
              ((regularTreeGraph 2).dist (regularTreeRoot 2) v : ℝ) :=
          (tsum_eq_sum (s := S) fun v hv ↦ by simp [hqS v hv]).symm
        have hts_p : ∑ v ∈ S, (p2T v).toReal *
            ((regularTreeGraph 2).dist (regularTreeRoot 2) v : ℝ) =
            ∑' v : RegularTreeVertex 2, (p2T v).toReal *
              ((regularTreeGraph 2).dist (regularTreeRoot 2) v : ℝ) :=
          (tsum_eq_sum (s := S) fun v hv ↦ by simp [hpS v hv]).symm
        have hts_eq : ∑' v : RegularTreeVertex 2, (q2T v).toReal *
            ((regularTreeGraph 2).dist (regularTreeRoot 2) v : ℝ) =
            ∑' u : RegularTreeVertex 2, (p2T u).toReal *
              ((regularTreeGraph 2).dist (regularTreeRoot 2) (σV u) : ℝ) := by
          rw [← σV.tsum_eq (fun v ↦ (q2T v).toReal *
            ((regularTreeGraph 2).dist (regularTreeRoot 2) v : ℝ))]
          refine tsum_congr fun u ↦ ?_
          rw [hq_perm, permutePMF_apply, Equiv.symm_apply_apply]
        have hts_half : ∑' u : RegularTreeVertex 2, (p2T u).toReal *
            ((regularTreeGraph 2).dist (regularTreeRoot 2) (σV u) : ℝ) =
            ∑' u : RegularTreeVertex 2, (1 / 2 : ℝ) * ((p2T u).toReal *
              ((regularTreeGraph 2).dist (regularTreeRoot 2) u : ℝ)) := by
          refine tsum_congr fun u ↦ ?_
          by_cases hu : p2T u = 0
          · simp [hu]
          · have hsp := simpleDist2_support_and_parity (2 * T) u hu
            let z := regularTreeTwoIsoIntLine u
            have hk_eq : z = 2 * (z / 2) := by omega
            have hk1 : -(T : ℤ) ≤ z / 2 := by omega
            have hk2 : z / 2 ≤ (T : ℤ) := by omega
            have hσV : regularTreeTwoIsoIntLine (σV u) = z / 2 := by
              change regularTreeTwoIsoIntLine (regularTreeTwoIsoIntLine.symm
                (σ (regularTreeTwoIsoIntLine u))) = z / 2
              rw [regularTreeTwoIsoIntLine_apply_symm]
              conv_lhs => rw [show regularTreeTwoIsoIntLine u = 2 * (z / 2) from hk_eq]
              exact hσ (z / 2) hk1 hk2
            rw [dist_regularTreeTwo_root, dist_regularTreeTwo_root, hσV]
            have hnat : z.natAbs = 2 * (z / 2).natAbs := by omega
            rw [hnat, Nat.cast_mul, Nat.cast_ofNat]
            ring
        rw [hts_q, hts_eq, hts_half, tsum_mul_left, hts_p]
    refine ⟨π, hπ_ne, ?_, fun hT3 ↦ ?_⟩
    · rw [hint_eq _ q2T (map_eval_permutedSimpleWalkMeasure _ _ π _ _) hqS,
        hint_eq _ p2T (map_eval_simpleWalkMeasure _ _ _ _) hpS, hZ_sum]
    · intro hdom
      have hq_perm : q2T = permutePMF σV p2T := by rw [hq_eq]; simp [show T ≠ 0 by omega]
      have hdom_eval := hdom.measure_upperSet_le (U := {k : ℕ | 2 * T ≤ k})
        MeasurableSet.of_discrete fun _ _ hxy hx ↦ le_trans hx hxy
      have hm1 : Measurable (fun s : ℕ → RegularTreeVertex 2 ↦
          (regularTreeGraph 2).dist (regularTreeRoot 2) (s (2 * T))) :=
        (Measurable.of_discrete (α := RegularTreeVertex 2)
          (f := fun v ↦ (regularTreeGraph 2).dist (regularTreeRoot 2) v)).comp
          (measurable_pi_apply (2 * T))
      have hm2 : Measurable (fun z : ℕ → RegularTreeVertex 2 ↦
          (regularTreeGraph 2).dist (regularTreeRoot 2) (z (2 * T)) + 2) :=
        (Measurable.of_discrete (α := RegularTreeVertex 2)
          (f := fun v ↦ (regularTreeGraph 2).dist (regularTreeRoot 2) v + 2)).comp
          (measurable_pi_apply (2 * T))
      have hS_pos : 0 < ((simpleWalkMeasure (regularTreeGraph 2) deg_pos_regularTreeTwo
          (regularTreeRoot 2)).map (fun s ↦
            (regularTreeGraph 2).dist (regularTreeRoot 2) (s (2 * T))))
          {k : ℕ | 2 * T ≤ k} := by
        rw [Measure.map_apply hm1 MeasurableSet.of_discrete,
          show (fun s : ℕ → RegularTreeVertex 2 ↦
              (regularTreeGraph 2).dist (regularTreeRoot 2) (s (2 * T))) ⁻¹' {k : ℕ | 2 * T ≤ k} =
            (fun s : ℕ → RegularTreeVertex 2 ↦ s (2 * T)) ⁻¹'
              {v : RegularTreeVertex 2 | 2 * T ≤ (regularTreeGraph 2).dist (regularTreeRoot 2) v}
            from rfl,
          ← Measure.map_apply (measurable_pi_apply (2 * T)) MeasurableSet.of_discrete,
          map_eval_simpleWalkMeasure]
        refine lt_of_lt_of_le (simpleDist2_extreme_pos (2 * T)) ?_
        have hmem : regularTreeTwoIsoIntLine.symm ((2 * T : ℕ) : ℤ) ∈
            {v : RegularTreeVertex 2 |
              2 * T ≤ (regularTreeGraph 2).dist (regularTreeRoot 2) v} := by
          change 2 * T ≤ (regularTreeGraph 2).dist (regularTreeRoot 2) _
          rw [dist_regularTreeTwo_root, regularTreeTwoIsoIntLine_apply_symm]
          omega
        rw [← PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
        exact measure_mono (Set.singleton_subset_iff.mpr hmem)
      have hZ_zero : ((permutedSimpleWalkMeasure (regularTreeGraph 2) deg_pos_regularTreeTwo π
          (regularTreeRoot 2)).map (fun z ↦
            (regularTreeGraph 2).dist (regularTreeRoot 2) (z (2 * T)) + 2))
          {k : ℕ | 2 * T ≤ k} = 0 := by
        rw [Measure.map_apply hm2 MeasurableSet.of_discrete,
          show (fun z : ℕ → RegularTreeVertex 2 ↦
              (regularTreeGraph 2).dist (regularTreeRoot 2) (z (2 * T)) + 2) ⁻¹'
              {k : ℕ | 2 * T ≤ k} =
            (fun z : ℕ → RegularTreeVertex 2 ↦ z (2 * T)) ⁻¹'
              {v : RegularTreeVertex 2 |
                2 * T ≤ (regularTreeGraph 2).dist (regularTreeRoot 2) v + 2} from rfl,
          ← Measure.map_apply (measurable_pi_apply (2 * T)) MeasurableSet.of_discrete,
          map_eval_permutedSimpleWalkMeasure]
        change q2T.toMeasure {v : RegularTreeVertex 2 |
          2 * T ≤ (regularTreeGraph 2).dist (regularTreeRoot 2) v + 2} = 0
        have hmem_zero : ∀ v ∈ {v : RegularTreeVertex 2 |
            2 * T ≤ (regularTreeGraph 2).dist (regularTreeRoot 2) v + 2}, q2T v = 0 := by
          intro v hv
          rw [hq_perm, permutePMF_apply]
          by_contra hne
          have hsp := simpleDist2_support_and_parity (2 * T) (σV.symm v) hne
          let z := regularTreeTwoIsoIntLine (σV.symm v)
          have hk_eq : z = 2 * (z / 2) := by omega
          have hσV : regularTreeTwoIsoIntLine v = z / 2 := by
            have hv_eq : v = σV (σV.symm v) := (σV.apply_symm_apply v).symm
            conv_lhs => rw [hv_eq]
            change regularTreeTwoIsoIntLine (regularTreeTwoIsoIntLine.symm
              (σ (regularTreeTwoIsoIntLine (σV.symm v)))) = z / 2
            rw [regularTreeTwoIsoIntLine_apply_symm]
            conv_lhs => rw [show regularTreeTwoIsoIntLine (σV.symm v) = 2 * (z / 2) from hk_eq]
            exact hσ (z / 2) (by omega) (by omega)
          have hdist_le : (regularTreeGraph 2).dist (regularTreeRoot 2) v ≤ T := by
            rw [dist_regularTreeTwo_root, hσV]; omega
          simp only [Set.mem_ofPred_eq] at hv
          omega
        rw [PMF.toMeasure_apply _ MeasurableSet.of_discrete, tsum_eq_zero_iff]
        intro v
        rw [Set.indicator_apply]
        split_ifs with hv
        · exact hmem_zero v hv
        · rfl
      rw [hZ_zero] at hdom_eval
      exact absurd hdom_eval (not_le_of_gt hS_pos)
  obtain ⟨π, _, hexp_half, _⟩ := hhalf 25
  refine ⟨hhalf, π, ?_⟩
  rw [show 2 * 25 = 50 by norm_num] at hexp_half
  have hm_S : ∀ t : ℕ,
      ∫ s, ((regularTreeGraph 2).dist (regularTreeRoot 2) (s t) : ℝ)
          ∂simpleWalkMeasure (regularTreeGraph 2) deg_pos_regularTreeTwo (regularTreeRoot 2) =
        ∑ v ∈ simpleBall2 t, (simpleDist2 t v).toReal *
          ((regularTreeGraph 2).dist (regularTreeRoot 2) v : ℝ) := fun t ↦ by
    have hm : Measurable (fun x : ℕ → RegularTreeVertex 2 ↦ x t) := measurable_pi_apply t
    have hf : Measurable (fun v : RegularTreeVertex 2 ↦
        ((regularTreeGraph 2).dist (regularTreeRoot 2) v : ℝ)) := Measurable.of_discrete
    have hfin : ∀ v ∉ simpleBall2 t, simpleDist2 t v = 0 := fun v hv ↦
      notMem_simpleBall2_eq_zero t hv
    have hint := integrable_dist_of_finite_support (regularTreeGraph 2) (regularTreeRoot 2)
      (simpleDist2 t) ⟨simpleBall2 t, hfin⟩
    rw [← integral_map hm.aemeasurable hf.aestronglyMeasurable, map_eval_simpleWalkMeasure,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ Nat.cast_nonneg _)
        hf.aestronglyMeasurable, lintegral_countable']
    simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      ENNReal.ofReal_natCast]
    change (∑' v : RegularTreeVertex 2,
      ((regularTreeGraph 2).dist (regularTreeRoot 2) v : ℝ≥0∞) * simpleDist2 t v).toReal = _
    rw [tsum_eq_sum (s := simpleBall2 t) fun v hv ↦ by rw [hfin v hv, mul_zero],
      ENNReal.toReal_sum fun v _ ↦
        ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ((simpleDist2 t).apply_ne_top v)]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, mul_comm]
  let M₁ : ℝ := ∑ v ∈ simpleBall2 50, (simpleDist2 50 v).toReal *
    ((regularTreeGraph 2).dist (regularTreeRoot 2) v : ℝ)
  let M₂ : ℝ := ∑ v ∈ simpleBall2 50, (simpleDist2 50 v).toReal *
    ((regularTreeGraph 2).dist (regularTreeRoot 2) v : ℝ) ^ 2
  let M₃ : ℝ := ∑ v ∈ simpleBall2 50, (simpleDist2 50 v).toReal *
    ((regularTreeGraph 2).dist (regularTreeRoot 2) v : ℝ) ^ 3
  let M₄ : ℝ := ∑ v ∈ simpleBall2 50, (simpleDist2 50 v).toReal *
    ((regularTreeGraph 2).dist (regularTreeRoot 2) v : ℝ) ^ 4
  have hM₂ : M₂ = 50 := by
    have h2 := (simpleWalk_two_moments 50).2.1
    change ∑ v ∈ simpleBall2 50, (simpleDist2 50 v).toReal *
      (regularTreeTwoIsoIntLine v : ℝ) ^ 2 = ((50 : ℕ) : ℝ) at h2
    have hcongr : ∑ v ∈ simpleBall2 50, (simpleDist2 50 v).toReal *
        ((regularTreeGraph 2).dist (regularTreeRoot 2) v : ℝ) ^ 2 =
        ∑ v ∈ simpleBall2 50, (simpleDist2 50 v).toReal *
          (regularTreeTwoIsoIntLine v : ℝ) ^ 2 := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [dist_regularTreeTwo_root, cast_natAbs_eq_abs, sq_abs]
    change M₂ = 50
    dsimp only [M₂]; rw [hcongr, h2]; norm_num
  have hM₄ : M₄ ≤ 7500 := by
    have h4 := (simpleWalk_two_moments 50).2.2
    change ∑ v ∈ simpleBall2 50, (simpleDist2 50 v).toReal *
      (regularTreeTwoIsoIntLine v : ℝ) ^ 4 ≤ 3 * ((50 : ℕ) : ℝ) ^ 2 at h4
    norm_num at h4
    have hcongr : ∑ v ∈ simpleBall2 50, (simpleDist2 50 v).toReal *
        ((regularTreeGraph 2).dist (regularTreeRoot 2) v : ℝ) ^ 4 =
        ∑ v ∈ simpleBall2 50, (simpleDist2 50 v).toReal *
          (regularTreeTwoIsoIntLine v : ℝ) ^ 4 := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [dist_regularTreeTwo_root, cast_natAbs_eq_abs,
        show |(regularTreeTwoIsoIntLine v : ℝ)| ^ 4 =
          (|(regularTreeTwoIsoIntLine v : ℝ)| ^ 2) ^ 2 by ring, sq_abs]
      ring
    change M₄ ≤ 7500
    dsimp only [M₄]; rw [hcongr]; exact h4
  have hCS1 : M₂ ^ 2 ≤ M₁ * M₃ := by
    let f : RegularTreeVertex 2 → ℝ := fun v ↦
      Real.sqrt ((simpleDist2 50 v).toReal * ((regularTreeGraph 2).dist (regularTreeRoot 2) v : ℝ))
    let g : RegularTreeVertex 2 → ℝ := fun v ↦
      Real.sqrt ((simpleDist2 50 v).toReal *
        ((regularTreeGraph 2).dist (regularTreeRoot 2) v : ℝ) ^ 3)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (simpleBall2 50) f g
    have hfg : ∑ v ∈ simpleBall2 50, f v * g v = M₂ := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      dsimp only [f, g]
      rw [← Real.sqrt_mul (mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)),
        show (simpleDist2 50 v).toReal * ((regularTreeGraph 2).dist (regularTreeRoot 2) v : ℝ) *
            ((simpleDist2 50 v).toReal *
              ((regularTreeGraph 2).dist (regularTreeRoot 2) v : ℝ) ^ 3) =
            ((simpleDist2 50 v).toReal *
              ((regularTreeGraph 2).dist (regularTreeRoot 2) v : ℝ) ^ 2) ^ 2 by ring,
        Real.sqrt_sq (mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))]
    have hf2 : ∑ v ∈ simpleBall2 50, f v ^ 2 = M₁ := Finset.sum_congr rfl fun v _ ↦ by
      dsimp only [f]
      exact Real.sq_sqrt (mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _))
    have hg2 : ∑ v ∈ simpleBall2 50, g v ^ 2 = M₃ := Finset.sum_congr rfl fun v _ ↦ by
      dsimp only [g]
      exact Real.sq_sqrt (mul_nonneg ENNReal.toReal_nonneg (pow_nonneg (Nat.cast_nonneg _) 3))
    rwa [hfg, hf2, hg2] at hcs
  have hCS2 : M₃ ^ 2 ≤ M₂ * M₄ := by
    let f : RegularTreeVertex 2 → ℝ := fun v ↦
      Real.sqrt ((simpleDist2 50 v).toReal *
        ((regularTreeGraph 2).dist (regularTreeRoot 2) v : ℝ) ^ 2)
    let g : RegularTreeVertex 2 → ℝ := fun v ↦
      Real.sqrt ((simpleDist2 50 v).toReal *
        ((regularTreeGraph 2).dist (regularTreeRoot 2) v : ℝ) ^ 4)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (simpleBall2 50) f g
    have hfg : ∑ v ∈ simpleBall2 50, f v * g v = M₃ := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      dsimp only [f, g]
      rw [← Real.sqrt_mul (mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)),
        show (simpleDist2 50 v).toReal *
              ((regularTreeGraph 2).dist (regularTreeRoot 2) v : ℝ) ^ 2 *
            ((simpleDist2 50 v).toReal *
              ((regularTreeGraph 2).dist (regularTreeRoot 2) v : ℝ) ^ 4) =
            ((simpleDist2 50 v).toReal *
              ((regularTreeGraph 2).dist (regularTreeRoot 2) v : ℝ) ^ 3) ^ 2 by ring,
        Real.sqrt_sq (mul_nonneg ENNReal.toReal_nonneg (pow_nonneg (Nat.cast_nonneg _) 3))]
    have hf2 : ∑ v ∈ simpleBall2 50, f v ^ 2 = M₂ := Finset.sum_congr rfl fun v _ ↦ by
      dsimp only [f]
      exact Real.sq_sqrt (mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
    have hg2 : ∑ v ∈ simpleBall2 50, g v ^ 2 = M₄ := Finset.sum_congr rfl fun v _ ↦ by
      dsimp only [g]
      exact Real.sq_sqrt (mul_nonneg ENNReal.toReal_nonneg (pow_nonneg (Nat.cast_nonneg _) 4))
    rwa [hfg, hf2, hg2] at hcs
  have hM₁_nn : 0 ≤ M₁ := Finset.sum_nonneg fun _ _ ↦
    mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
  have hM₃_nn : 0 ≤ M₃ := Finset.sum_nonneg fun _ _ ↦
    mul_nonneg ENNReal.toReal_nonneg (pow_nonneg (Nat.cast_nonneg _) 3)
  have hM₄_nn : 0 ≤ M₄ := Finset.sum_nonneg fun _ _ ↦
    mul_nonneg ENNReal.toReal_nonneg (pow_nonneg (Nat.cast_nonneg _) 4)
  have hM₂_4 : M₂ ^ 4 ≤ M₁ ^ 2 * (M₂ * M₄) := by
    calc M₂ ^ 4 = (M₂ ^ 2) ^ 2 := by ring
      _ ≤ (M₁ * M₃) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hCS1 2
      _ = M₁ ^ 2 * M₃ ^ 2 := by ring
      _ ≤ M₁ ^ 2 * (M₂ * M₄) := mul_le_mul_of_nonneg_left hCS2 (sq_nonneg _)
  have hM₁_gt_4 : 4 < M₁ := by
    have hM₂_3 : M₂ ^ 3 ≤ M₁ ^ 2 * M₄ := by
      have hmul : M₂ * M₂ ^ 3 ≤ M₂ * (M₁ ^ 2 * M₄) := by
        calc M₂ * M₂ ^ 3 = M₂ ^ 4 := by ring
          _ ≤ M₁ ^ 2 * (M₂ * M₄) := hM₂_4
          _ = M₂ * (M₁ ^ 2 * M₄) := by ring
      exact le_of_mul_le_mul_left hmul (by rw [hM₂]; norm_num)
    have h16 : 16 < M₁ ^ 2 := by nlinarith
    nlinarith
  have hM₁_eq : ∫ s, ((regularTreeGraph 2).dist (regularTreeRoot 2) (s 50) : ℝ)
      ∂simpleWalkMeasure (regularTreeGraph 2) deg_pos_regularTreeTwo (regularTreeRoot 2) = M₁ :=
    hm_S 50
  rw [hexp_half, hM₁_eq]
  linarith

end SimpleWalkTwoRemark

end Papers.arxiv_2302_00760
