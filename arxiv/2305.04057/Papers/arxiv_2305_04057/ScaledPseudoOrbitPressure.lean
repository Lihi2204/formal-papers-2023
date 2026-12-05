module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cai fangzhou, "Feldman-Katok pseudo-orbits
   and topological pressure", arXiv:2305.04057, https://arxiv.org/abs/2305.04057. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04057.ScaledPressure

/-!
# Pseudo-Orbit Scaled Pressure Equality

Formalization of the first part of Theorem 2.10 in Section 2.3 of Fangzhou Cai,
*Feldman-Katok pseudo-orbits and topological pressure* (`arXiv:2305.04057`): equality of
classical scaled topological pressure and pseudo-orbit scaled topological pressure
$Sdim(X, T, f, S) = PSdim(X, T, f, S)$ for an arbitrary continuous transformation $T : X \to X$
on a compact metric space (removing the Lipschitz continuity hypothesis of Cheng--Li, Theorem F).

## Main declarations

- `Papers.arxiv_2305_04057.sdim_eq_psdim`: Theorem 2.10(1), proving
  $Sdim(X, T, f, S) = PSdim(X, T, f, S)$ without Lipschitz continuity of $T$.

## Source correspondence

Corresponds to Theorem 2.10 (first assertion, lines 503–571) of
`main.tex` (`arXiv:2305.04057`).

## Formalization Notes

None.
-/

@[expose] public section

open ENNReal EReal ExpGrowth Filter Finset Function Set Topology
open scoped Topology NNReal

namespace Papers.arxiv_2305_04057

section Theorem2_10_Part1

private def seqBowenCylinder {Y : Type*} [PseudoMetricSpace Y] (m : ℕ) (r : ℝ)
    (u : Fin m → (ℕ → Y)) : Set (ℕ → Y) :=
  {z : ℕ → Y | ∀ i : Fin m, seqMetric (Dynamics.oneSidedShift^[i.1] z) (u i) < r}

private noncomputable def seqCoverSum {Y : Type*} [PseudoMetricSpace Y] (f : Y → ℝ) (s : ℝ)
    (Z : Set (ℕ → Y)) (m : ℕ) (r : ℝ) : ℝ≥0∞ :=
  ⨅ (𝒰 : Finset (Fin m → (ℕ → Y)))
    (_ : Z ⊆ ⋃ u ∈ 𝒰, seqBowenCylinder m r u),
    ∑ u ∈ 𝒰, ⨆ (z : ℕ → Y) (_ : z ∈ Z ∩ seqBowenCylinder m r u),
      ENNReal.ofReal (Real.exp (s * ∑ i ∈ Finset.range m, f (z i)))

private lemma seqCoverSum_def {Y : Type*} [PseudoMetricSpace Y] (f : Y → ℝ) (s : ℝ)
    (Z : Set (ℕ → Y)) (m : ℕ) (r : ℝ) :
    seqCoverSum f s Z m r =
      ⨅ (𝒰 : Finset (Fin m → (ℕ → Y)))
        (_ : Z ⊆ ⋃ u ∈ 𝒰, seqBowenCylinder m r u),
        ∑ u ∈ 𝒰, ⨆ (z : ℕ → Y) (_ : z ∈ Z ∩ seqBowenCylinder m r u),
          ENNReal.ofReal (Real.exp (s * ∑ i ∈ Finset.range m, f (z i))) := rfl

private def concatSeqTuple {Y : Type*} {m₁ m₂ : ℕ} (u₁ : Fin m₁ → (ℕ → Y))
    (u₂ : Fin m₂ → (ℕ → Y)) : Fin (m₁ + m₂) → (ℕ → Y) :=
  fun i ↦ if h : i.1 < m₁ then u₁ ⟨i.1, h⟩ else u₂ ⟨i.1 - m₁, by omega⟩

private lemma oneSidedShift_iterate_mem_alphaPseudoOrbitSet {Y : Type*} [PseudoMetricSpace Y]
    {T : Y → Y} {α : ℝ} {z : ℕ → Y} (hz : z ∈ alphaPseudoOrbitSet T α) (k : ℕ) :
    Dynamics.oneSidedShift^[k] z ∈ alphaPseudoOrbitSet T α := fun i ↦ by
  rw [Dynamics.oneSidedShift_iterate_apply, Dynamics.oneSidedShift_iterate_apply,
    show i + 1 + k = (i + k) + 1 by omega]
  exact hz (i + k)

private lemma poScaledSepSum_le_seqCoverSum {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    (T : Y → Y) (f : Y → ℝ) (S : ℝ → ℝ) (m : ℕ) {ε β : ℝ} (_hε : 0 < ε) :
    poScaledSepSum T f S m (2 * ε) β ≤
      seqCoverSum f (S (2 * ε)) (alphaPseudoOrbitSet T β) m ε := by
  classical
  rw [seqCoverSum_def]
  refine le_iInf₂ fun 𝒰 h𝒰 ↦ ?_
  rw [poScaledSepSum_def, seqScaledSepSum_def]
  refine iSup₂_le fun E hE ↦ ?_
  have hex : ∀ z : ℕ → Y, ∃ u : Fin m → (ℕ → Y),
      z ∈ E → u ∈ 𝒰 ∧ z ∈ seqBowenCylinder m ε u := fun z ↦ by
    by_cases hz : z ∈ E
    · obtain ⟨u, hu, hzcyl⟩ := Set.mem_iUnion₂.mp (h𝒰 (hE.1 hz))
      exact ⟨u, fun _ ↦ ⟨hu, hzcyl⟩⟩
    · exact ⟨fun _ ↦ z, fun h ↦ absurd h hz⟩
  choose ψ hψ using hex
  have hinj : Set.InjOn ψ (E : Set (ℕ → Y)) := fun z₁ hz₁ z₂ hz₂ heq ↦ by
    by_contra hne
    obtain ⟨i, hi, hsep⟩ := hE.2 hz₁ hz₂ hne
    have htri :
        seqMetric (Dynamics.oneSidedShift^[i] z₁) (Dynamics.oneSidedShift^[i] z₂) < 2 * ε := by
      calc seqMetric (Dynamics.oneSidedShift^[i] z₁) (Dynamics.oneSidedShift^[i] z₂)
          ≤ seqMetric (Dynamics.oneSidedShift^[i] z₁) (ψ z₁ ⟨i, hi⟩) +
              seqMetric (ψ z₁ ⟨i, hi⟩) (Dynamics.oneSidedShift^[i] z₂) := seqMetric_triangle _ _ _
        _ = seqMetric (Dynamics.oneSidedShift^[i] z₁) (ψ z₁ ⟨i, hi⟩) +
              seqMetric (Dynamics.oneSidedShift^[i] z₂) (ψ z₁ ⟨i, hi⟩) := by
            rw [seqMetric_comm (ψ z₁ ⟨i, hi⟩) _]
        _ < ε + ε := add_lt_add ((hψ z₁ hz₁).2 ⟨i, hi⟩) (heq ▸ (hψ z₂ hz₂).2 ⟨i, hi⟩)
        _ = 2 * ε := by ring
    have hcoord := dist_apply_le_two_pow_mul_seqMetric
      (Dynamics.oneSidedShift^[i] z₁) (Dynamics.oneSidedShift^[i] z₂) 0
    simp only [Dynamics.oneSidedShift_iterate_apply, zero_add, pow_zero, one_mul] at hcoord
    linarith
  calc ∑ z ∈ E, ENNReal.ofReal (Real.exp (S (2 * ε) * ∑ i ∈ Finset.range m, f (z i)))
      ≤ ∑ z ∈ E, ⨆ (w : ℕ → Y) (_ : w ∈ alphaPseudoOrbitSet T β ∩ seqBowenCylinder m ε (ψ z)),
          ENNReal.ofReal (Real.exp (S (2 * ε) * ∑ i ∈ Finset.range m, f (w i))) :=
        Finset.sum_le_sum fun z hz ↦ le_iSup₂ (f := fun (w : ℕ → Y)
            (_ : w ∈ alphaPseudoOrbitSet T β ∩ seqBowenCylinder m ε (ψ z)) ↦
          ENNReal.ofReal (Real.exp (S (2 * ε) * ∑ i ∈ Finset.range m, f (w i))))
          z ⟨hE.1 hz, (hψ z hz).2⟩
    _ = ∑ u ∈ E.image ψ,
          ⨆ (w : ℕ → Y) (_ : w ∈ alphaPseudoOrbitSet T β ∩ seqBowenCylinder m ε u),
            ENNReal.ofReal (Real.exp (S (2 * ε) * ∑ i ∈ Finset.range m, f (w i))) := by
        rw [Finset.sum_image fun a ha b hb hab ↦ hinj ha hb hab]
    _ ≤ ∑ u ∈ 𝒰,
          ⨆ (w : ℕ → Y) (_ : w ∈ alphaPseudoOrbitSet T β ∩ seqBowenCylinder m ε u),
            ENNReal.ofReal (Real.exp (S (2 * ε) * ∑ i ∈ Finset.range m, f (w i))) := by
        gcongr; intro u hu; rcases Finset.mem_image.mp hu with ⟨z, hz, rfl⟩; exact (hψ z hz).1

private lemma nat_le_two_pow (k : ℕ) : (k : ℝ) ≤ (2 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    push_cast; rw [pow_succ']; linarith

private lemma exists_tail_nat_of_pos {D ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 1 ≤ n ∧ 2 * D < ε * (2 : ℝ) ^ (n - 1) := by
  let k : ℕ := Nat.ceil (2 * D / ε) + 1
  refine ⟨k + 1, by omega, ?_⟩
  have hsub : k + 1 - 1 = k := by omega
  rw [hsub]
  have hk1 : 2 * D / ε < (k : ℝ) := by
    have hceil : 2 * D / ε ≤ (Nat.ceil (2 * D / ε) : ℝ) := Nat.le_ceil _
    have hk_cast : (k : ℝ) = (Nat.ceil (2 * D / ε) : ℝ) + 1 := by dsimp [k]; push_cast; ring
    linarith
  have hlt : 2 * D / ε < (2 : ℝ) ^ k := hk1.trans_le (nat_le_two_pow k)
  rw [div_lt_iff₀ hε] at hlt; linarith

private lemma seqCoverSum_pos_and_lt_top {Y : Type*} [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    (T : Y → Y) (f : C(Y, ℝ)) (s : ℝ) {r β : ℝ} (hr : 0 < r) (hβ : 0 ≤ β) (m : ℕ) :
    0 < seqCoverSum f s (alphaPseudoOrbitSet T β) m r ∧
      seqCoverSum f s (alphaPseudoOrbitSet T β) m r < ⊤ := by
  classical
  obtain ⟨C, _, hC⟩ := Dynamics.exists_abs_le_of_continuous f
  obtain ⟨x₀⟩ := ‹Nonempty Y›
  have horb_mem : (fun k ↦ T^[k] x₀) ∈ alphaPseudoOrbitSet T β :=
    isAlphaPseudoOrbit_orbit T hβ x₀
  refine ⟨?_, ?_⟩
  · refine lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (Real.exp_pos (-((m : ℝ) * |s| * C)))) ?_
    rw [seqCoverSum_def]
    refine le_iInf₂ fun 𝒰 h𝒰 ↦ ?_
    obtain ⟨u, hu𝒰, hucyl⟩ := Set.mem_iUnion₂.mp (h𝒰 horb_mem)
    have hpt : ENNReal.ofReal (Real.exp (-((m : ℝ) * |s| * C))) ≤
        ⨆ (z : ℕ → Y) (_ : z ∈ alphaPseudoOrbitSet T β ∩ seqBowenCylinder m r u),
          ENNReal.ofReal (Real.exp (s * ∑ i ∈ Finset.range m, f (z i))) := by
      refine le_trans ?_ (le_iSup₂ (f := fun (z : ℕ → Y)
          (_ : z ∈ alphaPseudoOrbitSet T β ∩ seqBowenCylinder m r u) ↦
        ENNReal.ofReal (Real.exp (s * ∑ i ∈ Finset.range m, f (z i))))
        (fun k ↦ T^[k] x₀) ⟨horb_mem, hucyl⟩)
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_of_abs_le ?_))
      rw [_root_.abs_mul, show (m : ℝ) * |s| * C = |s| * ((m : ℝ) * C) by ring]
      exact mul_le_mul_of_nonneg_left (abs_sum_range_le_mul f hC _ m) (abs_nonneg s)
    exact hpt.trans (Finset.single_le_sum (f := fun v ↦
      ⨆ (z : ℕ → Y) (_ : z ∈ alphaPseudoOrbitSet T β ∩ seqBowenCylinder m r v),
        ENNReal.ofReal (Real.exp (s * ∑ i ∈ Finset.range m, f (z i)))) (fun _ _ ↦ bot_le) hu𝒰)
  · obtain ⟨D, _, hD⟩ := exists_dist_le_of_compactSpace (X := Y)
    obtain ⟨n, hn1, htail⟩ := exists_tail_nat_of_pos (D := D) hr
    obtain ⟨l, _, cell, rep, hcell⟩ :=
      exists_finite_ball_partition (X := Y) (show 0 < r / 4 by positivity)
    let makeSeq : (Fin (m + n) → Fin l) → (ℕ → Y) :=
      fun w k ↦ if hk : k < m + n then rep (w ⟨k, hk⟩) else x₀
    let 𝒰 : Finset (Fin m → (ℕ → Y)) :=
      (Finset.univ : Finset (Fin (m + n) → Fin l)).image
        (fun w i ↦ Dynamics.oneSidedShift^[i.1] (makeSeq w))
    have hcov : alphaPseudoOrbitSet T β ⊆ ⋃ u ∈ 𝒰, seqBowenCylinder m r u := by
      intro z _
      let w : Fin (m + n) → Fin l := fun k ↦ cell (z k.1)
      refine Set.mem_iUnion₂.mpr ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ w), fun i ↦ ?_⟩
      by_cases hm0 : m = 0
      · exact Fin.elim0 (hm0 ▸ i)
      · exact seqMetric_iterate_shift_lt_of_prefix (x := z) (y := makeSeq w)
          (m := m) (n := n) hn1 hr
          (fun j hj ↦ by
            have hj_eq : makeSeq w j = rep (cell (z j)) := by simp [makeSeq, w, hj]
            rw [hj_eq]; exact (hcell (z j)).le)
          (fun j ↦ hD (z j) (makeSeq w j)) htail i.1 i.2
    rw [seqCoverSum_def]
    calc (⨅ (𝒰₀ : Finset (Fin m → (ℕ → Y)))
          (_ : alphaPseudoOrbitSet T β ⊆ ⋃ u ∈ 𝒰₀, seqBowenCylinder m r u),
          ∑ u ∈ 𝒰₀, ⨆ (z : ℕ → Y) (_ : z ∈ alphaPseudoOrbitSet T β ∩ seqBowenCylinder m r u),
            ENNReal.ofReal (Real.exp (s * ∑ i ∈ Finset.range m, f (z i))))
        ≤ ∑ u ∈ 𝒰, ⨆ (z : ℕ → Y) (_ : z ∈ alphaPseudoOrbitSet T β ∩ seqBowenCylinder m r u),
            ENNReal.ofReal (Real.exp (s * ∑ i ∈ Finset.range m, f (z i))) := iInf₂_le 𝒰 hcov
      _ ≤ ∑ _u ∈ 𝒰, ENNReal.ofReal (Real.exp ((m : ℝ) * |s| * C)) := by
          refine Finset.sum_le_sum fun u _ ↦ iSup₂_le fun z _ ↦
            ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
          exact (le_abs_self _).trans <| by
            rw [_root_.abs_mul, show (m : ℝ) * |s| * C = |s| * ((m : ℝ) * C) by ring]
            exact mul_le_mul_of_nonneg_left (abs_sum_range_le_mul f hC z m) (abs_nonneg s)
      _ = (𝒰.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp ((m : ℝ) * |s| * C)) := by simp
      _ < ⊤ := ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) ENNReal.ofReal_lt_top

private lemma seqCoverSum_submultiplicative {Y : Type*} [PseudoMetricSpace Y]
    (T : Y → Y) (f : Y → ℝ) (s r β : ℝ) (m₁ m₂ : ℕ) :
    seqCoverSum f s (alphaPseudoOrbitSet T β) (m₁ + m₂) r ≤
      seqCoverSum f s (alphaPseudoOrbitSet T β) m₁ r *
        seqCoverSum f s (alphaPseudoOrbitSet T β) m₂ r := by
  classical
  let Z := alphaPseudoOrbitSet T β
  by_cases hZ_emp : Z = ∅
  · have h0 : seqCoverSum f s Z (m₁ + m₂) r = 0 := by
      rw [seqCoverSum_def, ← nonpos_iff_eq_zero]
      exact (iInf₂_le (∅ : Finset _) (by simp [hZ_emp])).trans_eq (by simp)
    simp [Z, h0]
  obtain ⟨z₀, hz₀⟩ := Set.nonempty_iff_ne_empty.mpr hZ_emp
  have hpos_m : ∀ k : ℕ, 0 < seqCoverSum f s Z k r := fun k ↦ by
    refine lt_of_lt_of_le (ENNReal.ofReal_pos.mpr
      (Real.exp_pos (s * ∑ i ∈ Finset.range k, f (z₀ i)))) ?_
    rw [seqCoverSum_def]
    refine le_iInf₂ fun 𝒰 h𝒰 ↦ ?_
    obtain ⟨u, hu, hzcyl⟩ := Set.mem_iUnion₂.mp (h𝒰 hz₀)
    exact (le_iSup₂ (f := fun (z : ℕ → Y) (_ : z ∈ Z ∩ seqBowenCylinder k r u) ↦
      ENNReal.ofReal (Real.exp (s * ∑ i ∈ Finset.range k, f (z i))))
      z₀ ⟨hz₀, hzcyl⟩).trans (Finset.single_le_sum (f := fun v ↦
        ⨆ (z : ℕ → Y) (_ : z ∈ Z ∩ seqBowenCylinder k r v),
          ENNReal.ofReal (Real.exp (s * ∑ i ∈ Finset.range k, f (z i)))) (fun _ _ ↦ bot_le) hu)
  by_cases h1_top : seqCoverSum f s Z m₁ r = ⊤
  · rw [h1_top, ENNReal.top_mul (hpos_m m₂).ne']; exact le_top
  by_cases h2_top : seqCoverSum f s Z m₂ r = ⊤
  · rw [h2_top, ENNReal.mul_top (hpos_m m₁).ne']; exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ ?_
  set A₁ := seqCoverSum f s Z m₁ r
  set A₂ := seqCoverSum f s Z m₂ r
  obtain ⟨δ, hδ_pos, hδ_bound⟩ : ∃ δ : ℝ≥0, 0 < δ ∧
      (A₁ + δ) * (A₂ + δ) ≤ A₁ * A₂ + (η : ℝ≥0∞) := by
    have h1_t : Tendsto (fun t : ℝ≥0 ↦ A₁ + (t : ℝ≥0∞)) (𝓝 0) (𝓝 A₁) :=
      ((continuous_const.fun_add ENNReal.continuous_coe).tendsto 0).trans_eq (by simp)
    have h2_t : Tendsto (fun t : ℝ≥0 ↦ A₂ + (t : ℝ≥0∞)) (𝓝 0) (𝓝 A₂) :=
      ((continuous_const.fun_add ENNReal.continuous_coe).tendsto 0).trans_eq (by simp)
    have hcont : Tendsto (fun t : ℝ≥0 ↦ (A₁ + (t : ℝ≥0∞)) * (A₂ + (t : ℝ≥0∞)))
        (𝓝 0) (𝓝 (A₁ * A₂)) :=
      ENNReal.Tendsto.mul h1_t (Or.inr h2_top) h2_t (Or.inr h1_top)
    have hnhds : ∀ᶠ t : ℝ≥0 in 𝓝 0,
        (A₁ + (t : ℝ≥0∞)) * (A₂ + (t : ℝ≥0∞)) < A₁ * A₂ + (η : ℝ≥0∞) := by
      refine hcont.eventually (gt_mem_nhds ?_)
      exact ENNReal.lt_add_right (ENNReal.mul_ne_top h1_top h2_top)
        (ENNReal.coe_pos.mpr hη).ne'
    obtain ⟨ε₀, hε₀_pos, hε₀_ball⟩ := Metric.eventually_nhds_iff.mp hnhds
    let δ₀ : ℝ≥0 := ⟨ε₀ / 2, div_nonneg hε₀_pos.le (by norm_num)⟩
    refine ⟨δ₀, half_pos hε₀_pos, (hε₀_ball ?_).le⟩
    change |ε₀ / 2 - 0| < ε₀
    rw [sub_zero, abs_of_nonneg (div_nonneg hε₀_pos.le (by norm_num))]
    exact half_lt_self hε₀_pos
  have hlt₁ : A₁ < A₁ + (δ : ℝ≥0∞) :=
    ENNReal.lt_add_right h1_top (ENNReal.coe_pos.mpr hδ_pos).ne'
  have hlt₂ : A₂ < A₂ + (δ : ℝ≥0∞) :=
    ENNReal.lt_add_right h2_top (ENNReal.coe_pos.mpr hδ_pos).ne'
  obtain ⟨𝒰₁, h𝒰₁_cov, h𝒰₁_le⟩ : ∃ (𝒰₁ : Finset (Fin m₁ → (ℕ → Y)))
      (_ : Z ⊆ ⋃ u ∈ 𝒰₁, seqBowenCylinder m₁ r u),
      (∑ u ∈ 𝒰₁, ⨆ (z : ℕ → Y) (_ : z ∈ Z ∩ seqBowenCylinder m₁ r u),
        ENNReal.ofReal (Real.exp (s * ∑ i ∈ Finset.range m₁, f (z i)))) ≤ A₁ + (δ : ℝ≥0∞) := by
    by_contra! hnot
    exact not_lt_of_ge (by
      rw [show A₁ = seqCoverSum f s Z m₁ r from rfl, seqCoverSum_def]
      exact le_iInf₂ fun 𝒰₁ h𝒰₁ ↦ (hnot 𝒰₁ h𝒰₁).le) hlt₁
  obtain ⟨𝒰₂, h𝒰₂_cov, h𝒰₂_le⟩ : ∃ (𝒰₂ : Finset (Fin m₂ → (ℕ → Y)))
      (_ : Z ⊆ ⋃ u ∈ 𝒰₂, seqBowenCylinder m₂ r u),
      (∑ u ∈ 𝒰₂, ⨆ (z : ℕ → Y) (_ : z ∈ Z ∩ seqBowenCylinder m₂ r u),
        ENNReal.ofReal (Real.exp (s * ∑ i ∈ Finset.range m₂, f (z i)))) ≤ A₂ + (δ : ℝ≥0∞) := by
    by_contra! hnot
    exact not_lt_of_ge (by
      rw [show A₂ = seqCoverSum f s Z m₂ r from rfl, seqCoverSum_def]
      exact le_iInf₂ fun 𝒰₂ h𝒰₂ ↦ (hnot 𝒰₂ h𝒰₂).le) hlt₂
  let 𝒰 : Finset (Fin (m₁ + m₂) → (ℕ → Y)) :=
    (𝒰₁ ×ˢ 𝒰₂).image (fun p ↦ concatSeqTuple p.1 p.2)
  have h𝒰_cov : Z ⊆ ⋃ u ∈ 𝒰, seqBowenCylinder (m₁ + m₂) r u := by
    intro z hz
    obtain ⟨u₁, hu₁, hzcyl₁⟩ := Set.mem_iUnion₂.mp (h𝒰₁_cov hz)
    obtain ⟨u₂, hu₂, hzcyl₂⟩ := Set.mem_iUnion₂.mp
      (h𝒰₂_cov (oneSidedShift_iterate_mem_alphaPseudoOrbitSet hz m₁))
    refine Set.mem_iUnion₂.mpr ⟨concatSeqTuple u₁ u₂,
      Finset.mem_image.mpr ⟨(u₁, u₂), Finset.mem_product.mpr ⟨hu₁, hu₂⟩, rfl⟩, fun i ↦ ?_⟩
    dsimp only [concatSeqTuple]; split_ifs with hi
    · exact hzcyl₁ ⟨i.1, hi⟩
    · rw [show Dynamics.oneSidedShift^[i.1] z =
          Dynamics.oneSidedShift^[i.1 - m₁] (Dynamics.oneSidedShift^[m₁] z) by
        rw [← Function.iterate_add_apply, show i.1 - m₁ + m₁ = i.1 by omega]]
      exact hzcyl₂ ⟨i.1 - m₁, by omega⟩
  rw [seqCoverSum_def]
  calc (⨅ (𝒰₀ : Finset (Fin (m₁ + m₂) → (ℕ → Y)))
        (_ : Z ⊆ ⋃ u ∈ 𝒰₀, seqBowenCylinder (m₁ + m₂) r u),
        ∑ u ∈ 𝒰₀, ⨆ (z : ℕ → Y) (_ : z ∈ Z ∩ seqBowenCylinder (m₁ + m₂) r u),
          ENNReal.ofReal (Real.exp (s * ∑ i ∈ Finset.range (m₁ + m₂), f (z i))))
      ≤ ∑ p ∈ 𝒰₁ ×ˢ 𝒰₂,
          ⨆ (z : ℕ → Y)
            (_ : z ∈ Z ∩ seqBowenCylinder (m₁ + m₂) r (concatSeqTuple p.1 p.2)),
            ENNReal.ofReal (Real.exp (s * ∑ i ∈ Finset.range (m₁ + m₂), f (z i))) :=
        (iInf₂_le 𝒰 h𝒰_cov).trans (sum_image_le_of_nonneg (𝒰₁ ×ˢ 𝒰₂) _ _)
    _ ≤ ∑ p ∈ 𝒰₁ ×ˢ 𝒰₂,
          (⨆ (z : ℕ → Y) (_ : z ∈ Z ∩ seqBowenCylinder m₁ r p.1),
            ENNReal.ofReal (Real.exp (s * ∑ i ∈ Finset.range m₁, f (z i)))) *
          (⨆ (w : ℕ → Y) (_ : w ∈ Z ∩ seqBowenCylinder m₂ r p.2),
            ENNReal.ofReal (Real.exp (s * ∑ i ∈ Finset.range m₂, f (w i)))) := by
        refine Finset.sum_le_sum fun p _ ↦ iSup₂_le fun z ⟨hzZ, hzcyl⟩ ↦ ?_
        have hzcyl₁ : z ∈ seqBowenCylinder m₁ r p.1 := fun i ↦ by
          simpa [concatSeqTuple, i.2] using hzcyl ⟨i.1, by omega⟩
        have hzcyl₂ : Dynamics.oneSidedShift^[m₁] z ∈ seqBowenCylinder m₂ r p.2 := fun j ↦ by
          have h1 := hzcyl ⟨m₁ + j.1, by omega⟩
          dsimp only [concatSeqTuple] at h1
          rw [dite_eq_right (show ¬ m₁ + j.1 < m₁ by omega)] at h1
          have h1' : seqMetric (Dynamics.oneSidedShift^[m₁ + j.1] z) (p.2 j) < r := by
            simpa [show m₁ + j.1 - m₁ = j.1 by omega] using h1
          have hiter : Dynamics.oneSidedShift^[j.1] (Dynamics.oneSidedShift^[m₁] z) =
              Dynamics.oneSidedShift^[m₁ + j.1] z := by
            rw [← Function.iterate_add_apply, add_comm]
          rwa [hiter]
        have hsum_split : ∑ i ∈ Finset.range (m₁ + m₂), f (z i) =
            (∑ i ∈ Finset.range m₁, f (z i)) +
              (∑ j ∈ Finset.range m₂, f ((Dynamics.oneSidedShift^[m₁] z) j)) := by
          rw [Finset.sum_range_add]; congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Dynamics.oneSidedShift_iterate_apply, add_comm]
        rw [hsum_split, mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
        exact mul_le_mul'
          (le_iSup₂ (f := fun (w : ℕ → Y) (_ : w ∈ Z ∩ seqBowenCylinder m₁ r p.1) ↦
            ENNReal.ofReal (Real.exp (s * ∑ i ∈ Finset.range m₁, f (w i))))
            z ⟨hzZ, hzcyl₁⟩)
          (le_iSup₂ (f := fun (w : ℕ → Y) (_ : w ∈ Z ∩ seqBowenCylinder m₂ r p.2) ↦
            ENNReal.ofReal (Real.exp (s * ∑ i ∈ Finset.range m₂, f (w i))))
            (Dynamics.oneSidedShift^[m₁] z)
            ⟨oneSidedShift_iterate_mem_alphaPseudoOrbitSet hzZ m₁, hzcyl₂⟩)
    _ ≤ (A₁ + (δ : ℝ≥0∞)) * (A₂ + (δ : ℝ≥0∞)) := by
        rw [Finset.sum_product]
        have hfac : (∑ x ∈ 𝒰₁, ∑ y ∈ 𝒰₂,
            (⨆ z ∈ Z ∩ seqBowenCylinder m₁ r x,
              ENNReal.ofReal (Real.exp (s * ∑ i ∈ Finset.range m₁, f (z i)))) *
            ⨆ w ∈ Z ∩ seqBowenCylinder m₂ r y,
              ENNReal.ofReal (Real.exp (s * ∑ i ∈ Finset.range m₂, f (w i)))) =
            (∑ x ∈ 𝒰₁, ⨆ z ∈ Z ∩ seqBowenCylinder m₁ r x,
              ENNReal.ofReal (Real.exp (s * ∑ i ∈ Finset.range m₁, f (z i)))) *
            ∑ y ∈ 𝒰₂, ⨆ w ∈ Z ∩ seqBowenCylinder m₂ r y,
              ENNReal.ofReal (Real.exp (s * ∑ i ∈ Finset.range m₂, f (w i))) := by
          simp_rw [← Finset.mul_sum]; rw [Finset.sum_mul]
        exact hfac.le.trans (mul_le_mul' h𝒰₁_le h𝒰₂_le)
    _ ≤ A₁ * A₂ + (η : ℝ≥0∞) := hδ_bound

private lemma exists_alpha_seqCoverSum_le_scaledSpanSum {Y : Type*} [MetricSpace Y]
    [CompactSpace Y] [Nonempty Y] {T : Y → Y} (hT : Continuous T) (f : C(Y, ℝ)) (s₁ s₂ : ℝ)
    {ε D osc C : ℝ} (hε : 0 < ε) (hD : ∀ x y : Y, dist x y ≤ D) (hC : ∀ x : Y, |f x| ≤ C)
    (hosc : ∀ ⦃x y : Y⦄, dist x y ≤ ε → |f x - f y| ≤ osc) {m n : ℕ} (_hm : 1 ≤ m) (hn : 1 ≤ n)
    (htail : 2 * D < ε * (2 : ℝ) ^ (n - 1)) :
    ∃ α > (0 : ℝ),
      seqCoverSum f s₁ (alphaPseudoOrbitSet T α) m ε ≤
        ENNReal.ofReal (Real.exp ((|s₁| * osc + |s₁ - s₂| * C) * (m : ℝ) +
          (|s₁| + |s₁ - s₂|) * ((n : ℝ) * C))) *
          scaledSpanSum T f (fun _ ↦ s₂) (m + n) (ε / 8) := by
  classical
  obtain ⟨z₀⟩ := ‹Nonempty Y›
  let N : ℕ := 2 * (m + n)
  obtain ⟨δseq, α, hδ0, hδ_mono, hδ_last, hα_pos, _, hα_gap, hδ_uc⟩ :=
    Dynamics.exists_pos_delta_chain_of_continuous hT N (show 0 < ε / 8 by positivity)
  refine ⟨α, hα_pos, ?_⟩
  let K : ℝ≥0∞ := ENNReal.ofReal (Real.exp ((|s₁| * osc + |s₁ - s₂| * C) * (m : ℝ) +
    (|s₁| + |s₁ - s₂|) * ((n : ℝ) * C)))
  have hK_nz : K ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  rw [← ENNReal.inv_mul_le_iff hK_nz ENNReal.ofReal_ne_top, scaledSpanSum_def,
    Dynamics.metricBowenSpanSum_def]
  refine le_iInf₂ fun F hF ↦ ?_
  rw [ENNReal.inv_mul_le_iff hK_nz ENNReal.ofReal_ne_top, seqCoverSum_def]
  let padOrbit : Y → (ℕ → Y) := fun x k ↦ if k < m + n then T^[k] x else z₀
  let makeTuple : Y → (Fin m → (ℕ → Y)) :=
    fun x i ↦ Dynamics.oneSidedShift^[i.1] (padOrbit x)
  let 𝒰 : Finset (Fin m → (ℕ → Y)) := F.image makeTuple
  have h𝒰_cov : alphaPseudoOrbitSet T α ⊆ ⋃ u ∈ 𝒰, seqBowenCylinder m ε u := by
    intro z hz
    have hdrift : ∀ (k : ℕ) (hk : k < m + n),
        dist (T^[k] (z 0)) (z k) < δseq ⟨2 * k, by dsimp [N]; omega⟩ := by
      intro k hk; induction k with
      | zero => simpa using hδ0
      | succ k ih =>
        have hstep1 : dist (T (T^[k] (z 0))) (T (z k)) <
            δseq ⟨2 * k + 1, by dsimp [N]; omega⟩ := by
          have h1 := hδ_uc ⟨2 * k, by dsimp [N]; omega⟩ (ih (by omega)) 1 (by dsimp [N]; omega)
          simpa [Function.iterate_one] using h1
        have hgap := hα_gap ⟨2 * k + 1, by dsimp [N]; omega⟩
        have hidx : (⟨2 * k + 1, by dsimp [N]; omega⟩ : Fin N).succ =
            ⟨2 * (k + 1), by dsimp [N]; omega⟩ := by ext; dsimp; omega
        have hcast : (⟨2 * k + 1, by dsimp [N]; omega⟩ : Fin N).castSucc =
            ⟨2 * k + 1, by dsimp [N]; omega⟩ := rfl
        rw [hidx, hcast] at hgap
        calc dist (T^[k + 1] (z 0)) (z (k + 1))
            ≤ dist (T (T^[k] (z 0))) (T (z k)) + dist (T (z k)) (z (k + 1)) := by
              rw [Function.iterate_succ_apply']; exact dist_triangle _ _ _
          _ < δseq ⟨2 * k + 1, by dsimp [N]; omega⟩ + α := add_lt_add_of_lt_of_le hstep1 (hz k)
          _ < δseq ⟨2 * (k + 1), by dsimp [N]; omega⟩ := by linarith
    obtain ⟨x, hxF, hbow⟩ := hF (z 0) (Set.mem_univ _)
    refine Set.mem_iUnion₂.mpr ⟨makeTuple x, Finset.mem_image_of_mem _ hxF, fun i ↦ ?_⟩
    refine seqMetric_iterate_shift_lt_of_prefix (x := z) (y := padOrbit x)
      (m := m) (n := n) hn hε (fun j hj ↦ ?_) (fun j ↦ hD (z j) (padOrbit x j)) htail i.1 i.2
    have h1 : dist (T^[j] (z 0)) (z j) < ε / 8 :=
      (hdrift j hj).trans_le (hδ_last ▸ hδ_mono.monotone (Fin.le_def.mpr (by dsimp [N]; omega)))
    have h2 : dist (T^[j] (z 0)) (T^[j] x) ≤ ε / 8 := by
      rw [show m + n = (m + n - 1) + 1 by omega, Dynamics.bowenDist_succ,
        Finset.sup'_le_iff] at hbow
      exact hbow ⟨j, by omega⟩ (Finset.mem_univ _)
    have hy_eq : padOrbit x j = T^[j] x := by simp [padOrbit, hj]
    rw [hy_eq]
    have htri := dist_triangle (z j) (T^[j] (z 0)) (T^[j] x)
    rw [dist_comm (z j) (T^[j] (z 0))] at htri; linarith
  have hterm : ∀ x ∈ F,
      (⨆ (z : ℕ → Y) (_ : z ∈ alphaPseudoOrbitSet T α ∩ seqBowenCylinder m ε (makeTuple x)),
        ENNReal.ofReal (Real.exp (s₁ * ∑ i ∈ Finset.range m, f (z i)))) ≤
      K * ENNReal.ofReal (Real.exp (s₂ * birkhoffSum T f (m + n) x)) := fun x _ ↦ by
    refine iSup₂_le fun z ⟨_, hzcyl⟩ ↦ ?_
    dsimp only [K]; rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have hdist_lt : ∀ i < m, dist (z i) (T^[i] x) < ε := fun i hi ↦ by
      have hcoord := dist_apply_le_two_pow_mul_seqMetric
        (Dynamics.oneSidedShift^[i] z) (makeTuple x ⟨i, hi⟩) 0
      rw [pow_zero, one_mul] at hcoord
      dsimp only [makeTuple] at hcoord
      rw [Dynamics.oneSidedShift_iterate_apply, Dynamics.oneSidedShift_iterate_apply,
        zero_add] at hcoord
      have hpad : padOrbit x i = T^[i] x := by simp [padOrbit, show i < m + n by omega]
      rw [hpad] at hcoord; exact hcoord.trans_lt (hzcyl ⟨i, hi⟩)
    have hdiff_sum :
        |∑ i ∈ Finset.range m, f (z i) - ∑ i ∈ Finset.range m, f (T^[i] x)| ≤ (m : ℝ) * osc := by
      rw [← Finset.sum_sub_distrib]
      calc |∑ i ∈ Finset.range m, (f (z i) - f (T^[i] x))|
          ≤ ∑ i ∈ Finset.range m, |f (z i) - f (T^[i] x)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ Finset.range m, osc := Finset.sum_le_sum fun i hi ↦
            hosc (hdist_lt i (Finset.mem_range.mp hi)).le
        _ = (m : ℝ) * osc := by rw [Finset.sum_const, Finset.card_range, _root_.nsmul_eq_mul]
    have htail_sum :
        |∑ i ∈ Finset.range (m + n), f (T^[i] x) - ∑ i ∈ Finset.range m, f (T^[i] x)| ≤
          (n : ℝ) * C := by
      rw [Finset.sum_range_add, _root_.add_sub_cancel_left]
      exact abs_sum_range_le_mul f hC (fun j ↦ T^[m + j] x) n
    have hs2_le : |s₂| ≤ |s₁| + |s₁ - s₂| := by
      have htri : |(s₂ - s₁) + s₁| ≤ |s₂ - s₁| + |s₁| := abs_add_le (s₂ - s₁) s₁
      rw [_root_.sub_add_cancel, abs_sub_comm] at htri; linarith
    have h1 : s₁ * (∑ i ∈ Finset.range m, f (z i) - ∑ i ∈ Finset.range m, f (T^[i] x)) ≤
        |s₁| * ((m : ℝ) * osc) :=
      (le_abs_self _).trans <| by
        rw [_root_.abs_mul]; exact mul_le_mul_of_nonneg_left hdiff_sum (abs_nonneg _)
    have h2 : (s₁ - s₂) * ∑ i ∈ Finset.range m, f (T^[i] x) ≤
        |s₁ - s₂| * ((m : ℝ) * C) :=
      (le_abs_self _).trans <| by
        rw [_root_.abs_mul]
        exact mul_le_mul_of_nonneg_left
          (abs_sum_range_le_mul f hC (fun i ↦ T^[i] x) m) (abs_nonneg _)
    have h3 : s₂ * (∑ i ∈ Finset.range m, f (T^[i] x) - ∑ i ∈ Finset.range (m + n), f (T^[i] x)) ≤
        (|s₁| + |s₁ - s₂|) * ((n : ℝ) * C) :=
      (le_abs_self _).trans <| by
        rw [_root_.abs_mul, abs_sub_comm]
        exact mul_le_mul hs2_le htail_sum (abs_nonneg _) (by positivity)
    have hbirk : birkhoffSum T f (m + n) x = ∑ i ∈ Finset.range (m + n), f (T^[i] x) := rfl
    rw [hbirk]; linarith
  calc (⨅ (𝒰₀ : Finset (Fin m → (ℕ → Y)))
        (_ : alphaPseudoOrbitSet T α ⊆ ⋃ u ∈ 𝒰₀, seqBowenCylinder m ε u),
        ∑ u ∈ 𝒰₀, ⨆ (z : ℕ → Y) (_ : z ∈ alphaPseudoOrbitSet T α ∩ seqBowenCylinder m ε u),
          ENNReal.ofReal (Real.exp (s₁ * ∑ i ∈ Finset.range m, f (z i))))
      ≤ ∑ x ∈ F, ⨆ (z : ℕ → Y)
          (_ : z ∈ alphaPseudoOrbitSet T α ∩ seqBowenCylinder m ε (makeTuple x)),
          ENNReal.ofReal (Real.exp (s₁ * ∑ i ∈ Finset.range m, f (z i))) :=
        (iInf₂_le 𝒰 h𝒰_cov).trans (sum_image_le_of_nonneg F _ _)
    _ ≤ K * ∑ x ∈ F, ENNReal.ofReal (Real.exp (s₂ * birkhoffSum T f (m + n) x)) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm

/-- **Theorem 2.10(1)**: For any continuous map $T : X \to X$ on a nonempty compact metric space,
any $f \in C(X, \mathbb{R})$, and any scale function $S$, $Sdim(X, T, f, S) = PSdim(X, T, f, S)$
(removing the Lipschitz continuity assumption on $T$ in Cheng--Li, Theorem F). -/
theorem sdim_eq_psdim {Y : Type*} [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    {T : Y → Y} (hT : Continuous T) (f : C(Y, ℝ)) {S : ℝ → ℝ} (hS : IsScaleFunction S) :
    sdim T f S = psdim T f S := by
  classical
  refine le_antisymm ?_ ?_
  · rw [sdim_eq_sep T f hS, psdim_eq_sep T f hS]
    refine limsup_le_limsup ?_ (by isBoundedDefault) (by isBoundedDefault)
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε
    refine ereal_div_coe_le_div_coe (le_iInf₂ fun α hα ↦ expGrowthSup_monotone fun n ↦ ?_)
      (hS.1 ε hε)
    rcases eq_or_ne n 0 with rfl | hn0
    · rw [scaledSepSum_def, Dynamics.metricBowenSepSum_def]
      refine iSup₂_le fun E hE ↦ ?_
      have hE1 : E.card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy ↦ by
        by_contra hne
        have hbw := hE.2 hx hy hne
        linarith [hε.1, Dynamics.bowenDist_zero T x y]
      rcases E.eq_empty_or_nonempty with rfl | ⟨x, hxE⟩
      · simp
      · have hEx : E = {x} := Finset.eq_singleton_iff_unique_mem.mpr
          ⟨hxE, fun y hy ↦ Finset.card_le_one.mp hE1 y hy x hxE⟩
        have hsep1 :
            IsSeqBowenSeparated (alphaPseudoOrbitSet T α) 0 ε ({fun k ↦ T^[k] x} : Finset _) :=
          ⟨Finset.coe_singleton _ ▸ Set.singleton_subset_iff.mpr
            (isAlphaPseudoOrbit_orbit T hα.le x), by simp⟩
        rw [hEx, Finset.sum_singleton, birkhoffSum_zero, Pi.zero_apply, mul_zero,
          Real.exp_zero, ENNReal.ofReal_one]
        exact (by simp : (1 : ℝ≥0∞) ≤ ∑ z ∈ ({fun k ↦ T^[k] x} : Finset _),
          ENNReal.ofReal (Real.exp (S ε * ∑ i ∈ Finset.range 0, f (z i)))).trans
          (le_iSup₂ (f := fun (v : Finset (ℕ → Y))
              (_ : IsSeqBowenSeparated (alphaPseudoOrbitSet T α) 0 ε v) ↦
            ∑ z ∈ v, ENNReal.ofReal (Real.exp (S ε * ∑ i ∈ Finset.range 0, f (z i))))
            {fun k ↦ T^[k] x} hsep1)
    · rw [scaledSepSum_def, Dynamics.metricBowenSepSum_def]
      refine iSup₂_le fun E hE ↦ ?_
      let orb : Y → (ℕ → Y) := fun x k ↦ T^[k] x
      have hinj : Set.InjOn orb (E : Set Y) := fun x hx y hy hxy ↦ by
        by_contra hne
        have hbw := hE.2 hx hy hne; dsimp only at hbw
        cases n with
        | zero => exact absurd rfl hn0
        | succ m =>
          rw [Dynamics.bowenDist_succ, Finset.lt_sup'_iff] at hbw
          obtain ⟨i, _, hi⟩ := hbw
          have heq : orb x i.1 = orb y i.1 := congrFun hxy i.1
          dsimp [orb] at heq; rw [heq, dist_self] at hi; linarith [hε.1]
      have hsep_orb : IsSeqBowenSeparated (alphaPseudoOrbitSet T α) n ε (E.image orb) := by
        refine ⟨fun z hz ↦ ?_, fun z₁ hz₁ z₂ hz₂ hzne ↦ ?_⟩
        · rcases Finset.mem_image.mp (Finset.mem_coe.mp hz) with ⟨x, _, rfl⟩
          exact isAlphaPseudoOrbit_orbit T hα.le x
        · rcases Finset.mem_image.mp (Finset.mem_coe.mp hz₁) with ⟨x₁, hx₁, rfl⟩
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hz₂) with ⟨x₂, hx₂, rfl⟩
          have hbw := hE.2 hx₁ hx₂ (fun h ↦ hzne (congrArg orb h)); dsimp only at hbw
          cases n with
          | zero => exact absurd rfl hn0
          | succ m =>
            rw [Dynamics.bowenDist_succ, Finset.lt_sup'_iff] at hbw
            obtain ⟨i, _, hi⟩ := hbw; exact ⟨i.1, i.2, hi⟩
      calc ∑ x ∈ E, ENNReal.ofReal (Real.exp (S ε * birkhoffSum T f n x))
          = ∑ z ∈ E.image orb,
              ENNReal.ofReal (Real.exp (S ε * ∑ i ∈ Finset.range n, f (z i))) := by
            rw [Finset.sum_image fun a ha b hb hab ↦ hinj ha hb hab]; rfl
        _ ≤ poScaledSepSum T f S n ε α :=
            le_iSup₂ (f := fun (v : Finset (ℕ → Y))
                (_ : IsSeqBowenSeparated (alphaPseudoOrbitSet T α) n ε v) ↦
              ∑ z ∈ v, ENNReal.ofReal (Real.exp (S ε * ∑ i ∈ Finset.range n, f (z i))))
              (E.image orb) hsep_orb
  · rw [psdim_eq_sep T f hS, sdim_eq_sep T f hS]
    obtain ⟨ω, _, hω0, hω_bd⟩ := Dynamics.exists_uniform_osc_tendsto_zero f
    obtain ⟨C, _, hC⟩ := Dynamics.exists_abs_le_of_continuous f
    obtain ⟨D, _, hD⟩ := exists_dist_le_of_compactSpace (X := Y)
    refine limsup_scale_div_le_of_bound hS (by positivity : 0 < (2 : ℝ))
      (by positivity : 0 < (1 / 8 : ℝ)) hω0 C ?_
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / 2)] with ε hε
    rw [show (1 / 8 : ℝ) * ε = ε / 8 by ring]
    obtain ⟨n, hn1, htail⟩ := exists_tail_nat_of_pos (D := D) hε.1
    set e₀ : ℝ := |S (2 * ε)| * ω ε + |S (2 * ε) - S (ε / 8)| * C
    have hgrowth_le : (⨅ (α : ℝ) (_ : 0 < α),
          expGrowthSup (fun m ↦ poScaledSepSum T f S m (2 * ε) α)) ≤
        (e₀ : EReal) + expGrowthSup (fun m ↦ scaledSpanSum T f S m (ε / 8)) := by
      by_contra hnot; push Not at hnot
      obtain ⟨β, hβ_gt, hβ_lt⟩ := EReal.exists_between_coe_real hnot
      have hsp_lt : expGrowthSup (fun m ↦ scaledSpanSum T f S m (ε / 8)) <
          ((β - e₀ : ℝ) : EReal) := by
        generalize hx : expGrowthSup (fun m ↦ scaledSpanSum T f S m (ε / 8)) = x at hβ_gt ⊢
        induction x with
        | bot => exact EReal.bot_lt_coe _
        | top => rw [EReal.coe_add_top] at hβ_gt; exact absurd hβ_gt not_top_lt
        | coe v =>
          rw [← EReal.coe_add, EReal.coe_lt_coe_iff] at hβ_gt
          exact EReal.coe_lt_coe_iff.mpr (by linarith)
      obtain ⟨γ, hγ_gt, hγ_lt⟩ := EReal.exists_between_coe_real hsp_lt
      have hgap : 0 < β - (e₀ + γ) := by linarith [EReal.coe_lt_coe_iff.mp hγ_lt]
      have hshift_lt :
          expGrowthSup (fun m ↦ scaledSpanSum T f S (m + n) (ε / 8)) < (γ : EReal) := by
        rwa [expGrowthSup_shift_add (fun k ↦ scaledSpanSum T f S k (ε / 8)) n]
      obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (eventually_le_exp hshift_lt)
      let K₀ : ℝ := (|S (2 * ε)| + |S (2 * ε) - S (ε / 8)|) * ((n : ℝ) * C)
      obtain ⟨M₁, hM₁⟩ := exists_nat_ge (K₀ / (β - (e₀ + γ)))
      let m : ℕ := max (max M₀ M₁) 1
      have hm1 : 1 ≤ m := le_max_right _ _
      have hm_M₀ : M₀ ≤ m := (le_max_left M₀ M₁).trans (le_max_left _ _)
      have hm_M₁ : M₁ ≤ m := (le_max_right M₀ M₁).trans (le_max_left _ _)
      obtain ⟨α, hα_pos, hcov_le⟩ := exists_alpha_seqCoverSum_le_scaledSpanSum hT f
        (S (2 * ε)) (S (ε / 8)) hε.1 hD hC (fun _ _ hxy ↦ hω_bd hxy) hm1 hn1 htail
      have hsp_m : scaledSpanSum T f S (m + n) (ε / 8) ≤
          ENNReal.ofReal (Real.exp (γ * (m : ℝ))) := by
        have h1 := hM₀ m hm_M₀; rwa [← EReal.coe_natCast, ← EReal.coe_mul, EReal.exp_coe] at h1
      have hcov_m_le : seqCoverSum f (S (2 * ε)) (alphaPseudoOrbitSet T α) m ε ≤
          ENNReal.ofReal (Real.exp (β * (m : ℝ))) := by
        calc seqCoverSum f (S (2 * ε)) (alphaPseudoOrbitSet T α) m ε
            ≤ ENNReal.ofReal (Real.exp (e₀ * (m : ℝ) + K₀)) *
                scaledSpanSum T f S (m + n) (ε / 8) := hcov_le
          _ ≤ ENNReal.ofReal (Real.exp (e₀ * (m : ℝ) + K₀)) *
                ENNReal.ofReal (Real.exp (γ * (m : ℝ))) := by gcongr
          _ = ENNReal.ofReal (Real.exp (e₀ * (m : ℝ) + K₀ + γ * (m : ℝ))) := by
              rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
          _ ≤ ENNReal.ofReal (Real.exp (β * (m : ℝ))) := by
              refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
              have hK₀_le : K₀ ≤ (m : ℝ) * (β - (e₀ + γ)) :=
                ((div_le_iff₀ hgap).mp hM₁).trans
                  (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm_M₁) hgap.le)
              linarith
      let a : ℕ → ℝ := fun k ↦
        if k = 0 then 1 else (seqCoverSum f (S (2 * ε)) (alphaPseudoOrbitSet T α) k ε).toReal
      have ha_pos : ∀ k : ℕ, 0 < a k := fun k ↦ by
        dsimp only [a]; split_ifs
        · exact zero_lt_one
        · obtain ⟨hpos, htop⟩ := seqCoverSum_pos_and_lt_top T f (S (2 * ε)) hε.1 hα_pos.le k
          exact ENNReal.toReal_pos hpos.ne' htop.ne
      have ha_sub : Submultiplicative a := fun k₁ k₂ ↦ by
        by_cases hk₁ : k₁ = 0
        · subst hk₁; simp [a]
        · by_cases hk₂ : k₂ = 0
          · subst hk₂; simp [a]
          · dsimp only [a]
            rw [ite_eq_right (by omega : k₁ + k₂ ≠ 0), ite_eq_right hk₁, ite_eq_right hk₂,
              ← ENNReal.toReal_mul]
            have htop₁ := (seqCoverSum_pos_and_lt_top T f (S (2 * ε)) hε.1 hα_pos.le k₁).2.ne
            have htop₂ := (seqCoverSum_pos_and_lt_top T f (S (2 * ε)) hε.1 hα_pos.le k₂).2.ne
            have htop₁₂ :=
              (seqCoverSum_pos_and_lt_top T f (S (2 * ε)) hε.1 hα_pos.le (k₁ + k₂)).2.ne
            exact (ENNReal.toReal_le_toReal htop₁₂ (ENNReal.mul_ne_top htop₁ htop₂)).mpr
              (seqCoverSum_submultiplicative T f (S (2 * ε)) ε α k₁ k₂)
      have hcov_eq_ofReal : ∀ᶠ k : ℕ in atTop,
          seqCoverSum f (S (2 * ε)) (alphaPseudoOrbitSet T α) k ε = ENNReal.ofReal (a k) := by
        filter_upwards [eventually_ge_atTop 1] with k hk
        have htop := (seqCoverSum_pos_and_lt_top T f (S (2 * ε)) hε.1 hα_pos.le k).2.ne
        dsimp only [a]; rw [ite_eq_right (by omega : k ≠ 0), ENNReal.ofReal_toReal htop]
      have ham_real : a m ≤ Real.exp (β * (m : ℝ)) := by
        dsimp only [a]; rw [ite_eq_right (by omega : m ≠ 0)]
        have htop := (seqCoverSum_pos_and_lt_top T f (S (2 * ε)) hε.1 hα_pos.le m).2.ne
        rw [← ENNReal.ofReal_le_ofReal_iff (Real.exp_nonneg _), ENNReal.ofReal_toReal htop]
        exact hcov_m_le
      have hlog_le : Real.log (a m) / (m : ℝ) ≤ β := by
        rw [div_le_iff₀ (Nat.cast_pos.mpr hm1)]
        exact (Real.log_le_log (ha_pos m) ham_real).trans_eq (Real.log_exp _)
      have hle_beta : (⨅ (α' : ℝ) (_ : 0 < α'),
            expGrowthSup (fun k ↦ poScaledSepSum T f S k (2 * ε) α')) ≤ (β : EReal) := by
        refine (iInf₂_le α hα_pos).trans ?_
        calc expGrowthSup (fun k ↦ poScaledSepSum T f S k (2 * ε) α)
            ≤ expGrowthSup (fun k ↦ seqCoverSum f (S (2 * ε)) (alphaPseudoOrbitSet T α) k ε) :=
              expGrowthSup_monotone fun k ↦ poScaledSepSum_le_seqCoverSum T f S k hε.1
          _ = expGrowthSup (fun k ↦ ENNReal.ofReal (a k)) := expGrowthSup_congr hcov_eq_ofReal
          _ ≤ ((Real.log (a m) / (m : ℝ) : ℝ) : EReal) :=
              expGrowthSup_ofReal_le_log_div_of_submultiplicative ha_pos ha_sub hm1
          _ ≤ (β : EReal) := EReal.coe_le_coe_iff.mpr hlog_le
      exact not_le_of_gt hβ_lt hle_beta
    refine hgrowth_le.trans (add_le_add_right (expGrowthSup_monotone fun m ↦ ?_) _)
    exact Dynamics.metricBowenSpanSum_le_metricBowenSepSum T f Set.univ (S (ε / 8))
      (by linarith [hε.1]) m

end Theorem2_10_Part1


end Papers.arxiv_2305_04057
