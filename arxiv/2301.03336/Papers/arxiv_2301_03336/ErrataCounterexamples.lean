module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amor Fahem, Aref Jeribi, Najib Kaddachi,
   "On existence theorems of a functional differential equations in partially ordered Banach
   algebras", arXiv:2301.03336v1, https://arxiv.org/abs/2301.03336. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_03336.BlockMatrixFixedPoints
public import Papers.arxiv_2301_03336.QFDE

/-!
# Counterexamples on Genuine Carriers for Source Discrepancies in `arXiv:2301.03336v1`

This module contains compiling Lean 4 counterexamples on the paper's actual carriers
(`C([0, 1], ℝ)`, `ℝ × ℝ`, and `ℝ`) verifying every item recorded in
`Papers/arxiv_2301_03336/README.md` (`## Formalization Notes`).

## Main declarations

- `Papers.arxiv_2301_03336.erratum_section3_orderClosed_vs_compat`: counterexample on
  `ℝ × ℝ` with strict-first-coordinate cone showing that `[OrderClosedTopology]` is strictly
  stronger than `IsOrderRegular` plus `IsOrderNormCompatible` (Theorem 3.2).
- `Papers.arxiv_2301_03336.erratum_section3_thm32_compact_chain`: counterexample on a
  two-dimensional partially ordered Banach algebra showing that Theorem 3.2 fails
  when order-norm compatibility is assumed only on compact chains of `S` (`main.tex:488`) rather
  than on all of `S`.
- `Papers.arxiv_2301_03336.erratum_section4_nonstrict_contraction`: counterexample on the
  partially ordered Banach algebra `C([0, 1], ℝ)` to the literal non-strict bound
  $M \psi(r) \le r$ (and the parenthesized bound $M \psi_B(\psi_\phi(\psi_C(r))) + \psi_A(r) \le
  r$) in Section 4 (Theorem 4.1 `\label{th1}`, Corollaries 4.1–4.4, Theorem 4.2 `\label{th2}`),
  satisfying all hypotheses including partial boundedness of `A`, `B`, and `C`.
- `Papers.arxiv_2301_03336.erratum_section4_cor43_invariance`: counterexample on the
  partially ordered Banach algebra `ℝ × ℝ` showing that literal Corollary 4.3 and
  Corollary 4.4 are false without Theorem 4.2's $S$-invariance hypothesis
  $\forall x, y \in S,\ A x + T x \cdot T' y \in S$ (using only literal `(iv)`:
  $x = A x + T x \cdot T' y,\, y \in S \Rightarrow x \in S$).
- `Papers.arxiv_2301_03336.erratum_section5_minus_denominator_vanishes`: counterexample on
  `C([0, 1], ℝ)` showing that the denominator $1 - b(t)|x(t)|$ written in `(1.1)`, Definition 5.1,
  Remark 5.1, and Steps 1–3 vanishes at $b \equiv 1, x \equiv 1$.
- `Papers.arxiv_2301_03336.erratum_section5_C_not_monotone_and_not_compact`: counterexample on
  `C([0, 1], ℝ)` showing that for $b \equiv 1, p \equiv 0$, the operator $C$ is neither monotone
  nor partially compact on `C([0, 1], ℝ)` (since $x_n(t) = t^n$ is a bounded decreasing chain
  whose images $(C x_n)(t) = (1 + t^n)^{-1}$ have no uniformly convergent subsequence).
- `Papers.arxiv_2301_03336.erratum_section5_H3_strict_at_diagonal`: counterexample showing that
  the strict lower bound $0 < f_i(t, x) - f_i(t, y)$ in $(\mathcal{H}_3)$ for $x \ge y$ is
  unsatisfiable at $x = y$.
- `Papers.arxiv_2301_03336.erratum_section5_p_zero_unbounded`: counterexample showing that
  $k$-contractivity of $p(t, \cdot)$ does not imply $|p(t, u)| \le k$ without bounding $p(t, 0)$.
- `Papers.arxiv_2301_03336.erratum_section5_initial_quotient_denominator`: counterexample
  showing that $u(0) \le x_0$ and $v(0) \le y_0$ do not imply
  $(u(0) - f_1(0, u(0))) / f_2(0, v(0)) \le (x_0 - f_1(0, x_0)) / f_2(0, y_0)$.
- `Papers.arxiv_2301_03336.erratum_section5_remark51_converse`: counterexample on
  `C([0, 1], ℝ)` showing that the converse of Remark 5.1 fails without
  initial-value uniqueness at $t = 0$.
- `Papers.arxiv_2301_03336.erratum_section5_y0_compat`: counterexample on `C([0, 1], ℝ)`
  showing that Theorem 5.1 fails without the initial compatibility hypothesis
  `hy₀_compat` even when $(0, 0)$ is a lower solution and smallness holds.
-/

public section

namespace Papers.arxiv_2301_03336

open Set Filter Metric Bornology Topology

private lemma isDFunction_zero : IsDFunction (fun _ : ℝ ↦ (0 : ℝ)) :=
  ⟨fun _ _ ↦ le_rfl, fun _ _ _ _ _ ↦ le_rfl,
    continuous_const.continuousOn.upperSemicontinuousOn, rfl⟩

private lemma real_mono_subseq (u : ℕ → ℝ) (L : ℝ) (φ : ℕ → ℕ)
    (hmono : Monotone u) (hφ : StrictMono φ) (hlim : Tendsto (u ∘ φ) atTop (nhds L)) :
    Tendsto u atTop (nhds L) := by
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨k, hk⟩ := ((tendsto_order.1 hlim).1 a ha).exists
    filter_upwards [eventually_ge_atTop (φ k)] with n hn
    exact hk.trans_le (hmono hn)
  · refine Eventually.of_forall fun n ↦ ?_
    have hleL : u (φ n) ≤ L := Monotone.ge_of_tendsto (hmono.comp hφ.monotone) hlim n
    exact (hmono (hφ.id_le n)).trans_lt (hleL.trans_lt hb)

private lemma real_mon_or_anti_subseq (u : ℕ → ℝ) (L : ℝ) (φ : ℕ → ℕ)
    (hmon : Monotone u ∨ Antitone u) (hφ : StrictMono φ)
    (hlim : Tendsto (u ∘ φ) atTop (nhds L)) :
    Tendsto u atTop (nhds L) := by
  rcases hmon with hmono | hanti
  · exact real_mono_subseq u L φ hmono hφ hlim
  · have hneg : Tendsto (fun n ↦ -u n) atTop (nhds (-L)) :=
      real_mono_subseq _ (-L) φ (fun _ _ h ↦ neg_le_neg (hanti h)) hφ hlim.neg
    simpa only [neg_neg] using hneg.neg

private lemma cauchySeq_of_lipschitz {α : Type*} [MetricSpace α] {u : ℕ → α}
    (hu : CauchySeq u) (f : α → ℝ) (hf : ∀ a b : α, |f a - f b| ≤ dist a b) :
    CauchySeq fun n ↦ f (u n) := by
  rw [Metric.cauchySeq_iff] at hu ⊢
  intro ε hε; obtain ⟨N, hN⟩ := hu ε hε
  exact ⟨N, fun m hm n hn ↦ by rw [Real.dist_eq]; exact (hf _ _).trans_lt (hN m hm n hn)⟩

section SectionThreeCounterexamples

@[ext]
private structure StrictFirstCone where
  x : ℝ
  y : ℝ

private instance instZeroStrictFirstCone : Zero StrictFirstCone := ⟨⟨0, 0⟩⟩
private instance instOneStrictFirstCone : One StrictFirstCone := ⟨⟨1, 1⟩⟩
private instance instAddStrictFirstCone : Add StrictFirstCone := ⟨fun a b ↦ ⟨a.x + b.x, a.y + b.y⟩⟩
private instance instNegStrictFirstCone : Neg StrictFirstCone := ⟨fun a ↦ ⟨-a.x, -a.y⟩⟩
private instance instSubStrictFirstCone : Sub StrictFirstCone := ⟨fun a b ↦ ⟨a.x - b.x, a.y - b.y⟩⟩
private instance instMulStrictFirstCone : Mul StrictFirstCone := ⟨fun a b ↦ ⟨a.x * b.x, a.y * b.y⟩⟩
private instance instNormStrictFirstCone : Norm StrictFirstCone := ⟨fun a ↦ max |a.x| |a.y|⟩

private instance instAddCommGroupStrictFirstCone : AddCommGroup StrictFirstCone where
  nsmul := nsmulRec; zsmul := zsmulRec
  add_assoc a b c := StrictFirstCone.ext (add_assoc a.x b.x c.x) (add_assoc a.y b.y c.y)
  zero_add a := StrictFirstCone.ext (zero_add a.x) (zero_add a.y)
  add_zero a := StrictFirstCone.ext (add_zero a.x) (add_zero a.y)
  neg_add_cancel a := StrictFirstCone.ext (neg_add_cancel a.x) (neg_add_cancel a.y)
  add_comm a b := StrictFirstCone.ext (add_comm a.x b.x) (add_comm a.y b.y)
  sub_eq_add_neg a b := StrictFirstCone.ext (sub_eq_add_neg a.x b.x) (sub_eq_add_neg a.y b.y)

private instance instCommRingStrictFirstCone : CommRing StrictFirstCone where
  left_distrib a b c := StrictFirstCone.ext (mul_add a.x b.x c.x) (mul_add a.y b.y c.y)
  right_distrib a b c := StrictFirstCone.ext (add_mul a.x b.x c.x) (add_mul a.y b.y c.y)
  zero_mul a := StrictFirstCone.ext (zero_mul a.x) (zero_mul a.y)
  mul_zero a := StrictFirstCone.ext (mul_zero a.x) (mul_zero a.y)
  mul_assoc a b c := StrictFirstCone.ext (mul_assoc a.x b.x c.x) (mul_assoc a.y b.y c.y)
  one_mul a := StrictFirstCone.ext (one_mul a.x) (one_mul a.y)
  mul_one a := StrictFirstCone.ext (mul_one a.x) (mul_one a.y)
  mul_comm a b := StrictFirstCone.ext (mul_comm a.x b.x) (mul_comm a.y b.y)

private instance instMetricSpaceStrictFirstCone : MetricSpace StrictFirstCone where
  dist a b := max |a.x - b.x| |a.y - b.y|
  dist_self a := by simp
  dist_comm a b := by
    rw [abs_sub_comm a.x b.x, abs_sub_comm a.y b.y]
  dist_triangle a b c := by
    exact max_le
      ((abs_sub_le a.x b.x c.x).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
      ((abs_sub_le a.y b.y c.y).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))
  eq_of_dist_eq_zero {a b} h := by
    change max |a.x - b.x| |a.y - b.y| = 0 at h
    exact StrictFirstCone.ext
      (sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm ((le_max_left _ _).trans h.le) (abs_nonneg _))))
      (sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm ((le_max_right _ _).trans h.le) (abs_nonneg _))))

private instance instNormedRingStrictFirstCone : NormedRing StrictFirstCone where
  __ := instNormStrictFirstCone; __ := instCommRingStrictFirstCone; __ :=
    instMetricSpaceStrictFirstCone
  dist_eq a b := by
    change max |a.x - b.x| |a.y - b.y| = max |-a.x + b.x| |-a.y + b.y|
    rw [show -a.x + b.x = -(a.x - b.x) by ring, show -a.y + b.y = -(a.y - b.y) by ring,
      abs_neg, abs_neg]
  norm_mul_le a b := by
    change max |a.x * b.x| |a.y * b.y| ≤ max |a.x| |a.y| * max |b.x| |b.y|
    rw [abs_mul, abs_mul]
    have ha_nn : 0 ≤ max |a.x| |a.y| := le_trans (abs_nonneg a.x) (le_max_left _ _)
    exact max_le (mul_le_mul (le_max_left _ _) (le_max_left _ _) (abs_nonneg _) ha_nn)
      (mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) ha_nn)

private lemma strictFirstCone_tendsto_iff (u : ℕ → StrictFirstCone) (l : StrictFirstCone) :
    Tendsto u atTop (nhds l) ↔
      Tendsto (fun n ↦ (u n).x) atTop (nhds l.x) ∧
        Tendsto (fun n ↦ (u n).y) atTop (nhds l.y) := by
  simp only [Metric.tendsto_atTop]
  refine ⟨fun h ↦ ⟨fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩, fun ⟨hx, hy⟩ ε hε ↦ ?_⟩
  · obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N, fun n hn ↦ by
      have hlt : max |(u n).x - l.x| |(u n).y - l.y| < ε := hN n hn
      rw [Real.dist_eq]; exact (le_max_left _ _).trans_lt hlt⟩
  · obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N, fun n hn ↦ by
      have hlt : max |(u n).x - l.x| |(u n).y - l.y| < ε := hN n hn
      rw [Real.dist_eq]; exact (le_max_right _ _).trans_lt hlt⟩
  · obtain ⟨N₁, hN₁⟩ := hx ε hε; obtain ⟨N₂, hN₂⟩ := hy ε hε
    exact ⟨max N₁ N₂, fun n hn ↦ by
      change max |(u n).x - l.x| |(u n).y - l.y| < ε
      exact max_lt (by simpa only [Real.dist_eq] using hN₁ n (le_trans (le_max_left _ _) hn))
        (by simpa only [Real.dist_eq] using hN₂ n (le_trans (le_max_right _ _) hn))⟩

private instance instCompleteSpaceStrictFirstCone : CompleteSpace StrictFirstCone := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨lx, hlx⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_lipschitz hu StrictFirstCone.x fun a b ↦ le_max_left _ _)
  obtain ⟨ly, hly⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_lipschitz hu StrictFirstCone.y fun a b ↦ le_max_right _ _)
  exact ⟨⟨lx, ly⟩, (strictFirstCone_tendsto_iff u ⟨lx, ly⟩).2 ⟨hlx, hly⟩⟩

private instance instPartialOrderStrictFirstCone : PartialOrder StrictFirstCone where
  le a b := a = b ∨ (a.x < b.x ∧ a.y ≤ b.y)
  le_refl _ := Or.inl rfl
  le_trans _ _ _ hab hbc := hab.elim (fun h ↦ h ▸ hbc) fun ⟨hx₁, hy₁⟩ ↦
    hbc.elim (fun h ↦ h ▸ Or.inr ⟨hx₁, hy₁⟩) fun ⟨hx₂, hy₂⟩ ↦ Or.inr ⟨hx₁.trans hx₂, hy₁.trans hy₂⟩
  le_antisymm _ _ hab hba := hab.elim id fun ⟨hx₁, _⟩ ↦
    hba.elim (fun h ↦ h.symm) fun ⟨hx₂, _⟩ ↦ absurd (hx₁.trans hx₂) (lt_irrefl _)

private instance instIsOrderedAddMonoidStrictFirstCone : IsOrderedAddMonoid StrictFirstCone where
  add_le_add_left _ _ hab c := hab.elim (fun h ↦ h ▸ le_rfl)
    fun ⟨hx, hy⟩ ↦ Or.inr ⟨add_lt_add_left hx c.x, add_le_add_left hy c.y⟩

private instance instPosMulMonoStrictFirstCone : PosMulMono StrictFirstCone where
  mul_le_mul_of_nonneg_left a ha _ _ hbc := by
    rcases ha with h0a | ⟨hax, hay⟩
    · rw [← h0a, zero_mul, zero_mul]
    · rcases hbc with rfl | ⟨hbcx, hbcy⟩
      · exact le_rfl
      · change (0 : ℝ) < a.x at hax; change (0 : ℝ) ≤ a.y at hay
        exact Or.inr ⟨mul_lt_mul_of_pos_left hbcx hax, mul_le_mul_of_nonneg_left hbcy hay⟩

private instance instMulPosMonoStrictFirstCone : MulPosMono StrictFirstCone where
  mul_le_mul_of_nonneg_right c hc a b hab := by
    rw [mul_comm a c, mul_comm b c]; exact mul_le_mul_of_nonneg_left hab hc

private lemma sfc_mono_xy {u : ℕ → StrictFirstCone} (h : Monotone u) :
    Monotone (fun k ↦ (u k).x) ∧ Monotone (fun k ↦ (u k).y) :=
  ⟨fun _ _ hab ↦ (h hab).elim (fun e ↦ (congrArg StrictFirstCone.x e).le) (fun p ↦ p.1.le),
   fun _ _ hab ↦ (h hab).elim (fun e ↦ (congrArg StrictFirstCone.y e).le) (fun p ↦ p.2)⟩

private lemma sfc_anti_xy {u : ℕ → StrictFirstCone} (h : Antitone u) :
    Antitone (fun k ↦ (u k).x) ∧ Antitone (fun k ↦ (u k).y) :=
  ⟨fun _ _ hab ↦ (h hab).elim (fun e ↦ (congrArg StrictFirstCone.x e).le) (fun p ↦ p.1.le),
   fun _ _ hab ↦ (h hab).elim (fun e ↦ (congrArg StrictFirstCone.y e).le) (fun p ↦ p.2)⟩

/-- Counterexample on `ℝ × ℝ` with componentwise ring operations/sup norm and cone
`K' = {(x, y) | x > 0 ∧ y ≥ 0} ∪ {(0, 0)}` (`a ≤ b ↔ a = b ∨ (a.1 < b.1 ∧ a.2 ≤ b.2)`),
showing that `[OrderClosedTopology]` is strictly stronger than `IsOrderRegular` plus
`IsOrderNormCompatible`: `IsOrderRegular` and `IsOrderNormCompatible` both hold, yet
`u n = (1 / (n + 1), 1) ≥ 0` converges to `(0, 1) ≱ 0`. -/
theorem erratum_section3_orderClosed_vs_compat :
    ∃ (E : Type) (_ : NormedRing E) (_ : CompleteSpace E) (_ : PartialOrder E)
      (_ : IsOrderedAddMonoid E) (_ : PosMulMono E) (_ : MulPosMono E),
      IsOrderRegular E ∧ IsOrderNormCompatible E ∧ ¬ OrderClosedTopology E ∧
      ∃ (u : ℕ → E) (l : E), (∀ n, 0 ≤ u n) ∧ Tendsto u atTop (nhds l) ∧ ¬ (0 ≤ l) := by
  have hreg : IsOrderRegular StrictFirstCone := by
    refine ⟨fun u xStar hmono hlim n ↦ ?_, fun u xStar hanti hlim n ↦ ?_⟩
    · obtain ⟨hx_mono, hy_mono⟩ := sfc_mono_xy hmono
      have hxy := (strictFirstCone_tendsto_iff u xStar).1 hlim
      rcases (hx_mono.ge_of_tendsto hxy.1 n).eq_or_lt with hxeq | hxlt
      · have hev : ∀ᶠ k in atTop, u k = u n := eventually_atTop.2 ⟨n, fun k hk ↦
          (hmono hk).elim (fun e ↦ e.symm) fun hlt ↦ by
            have := hx_mono.ge_of_tendsto hxy.1 k; linarith [hxeq, hlt.1]⟩
        exact Or.inl (tendsto_nhds_unique
          (Filter.Tendsto.congr' (hev.mono fun _ h ↦ h.symm) tendsto_const_nhds) hlim)
      · exact Or.inr ⟨hxlt, hy_mono.ge_of_tendsto hxy.2 n⟩
    · obtain ⟨hx_anti, hy_anti⟩ := sfc_anti_xy hanti
      have hxy := (strictFirstCone_tendsto_iff u xStar).1 hlim
      rcases (hx_anti.le_of_tendsto hxy.1 n).eq_or_lt with hxeq | hxlt
      · have hev : ∀ᶠ k in atTop, u k = u n := eventually_atTop.2 ⟨n, fun k hk ↦
          (hanti hk).elim id fun hlt ↦ by
            have := hx_anti.le_of_tendsto hxy.1 k; linarith [hxeq, hlt.1]⟩
        exact Or.inl (tendsto_nhds_unique hlim
          (Filter.Tendsto.congr' (hev.mono fun _ h ↦ h.symm) tendsto_const_nhds))
      · exact Or.inr ⟨hxlt, hy_anti.le_of_tendsto hxy.2 n⟩
  have hcompat : IsOrderNormCompatible StrictFirstCone := by
    intro u xStar _ hmon ⟨φ, hφ, hφ_lim⟩
    have hsub := (strictFirstCone_tendsto_iff _ _).1 hφ_lim
    exact (strictFirstCone_tendsto_iff _ _).2
      ⟨real_mon_or_anti_subseq _ _ φ
        (hmon.elim (fun h ↦ Or.inl (sfc_mono_xy h).1) (fun h ↦ Or.inr (sfc_anti_xy h).1)) hφ hsub.1,
       real_mon_or_anti_subseq _ _ φ
        (hmon.elim (fun h ↦ Or.inl (sfc_mono_xy h).2) (fun h ↦ Or.inr (sfc_anti_xy h).2)) hφ hsub.2⟩
  let u : ℕ → StrictFirstCone := fun n ↦ ⟨1 / ((n : ℝ) + 1), 1⟩
  let l : StrictFirstCone := ⟨0, 1⟩
  have hu0 : ∀ n, (0 : StrictFirstCone) ≤ u n := fun n ↦
    Or.inr ⟨by change (0 : ℝ) < 1 / ((n : ℝ) + 1); positivity,
      by change (0 : ℝ) ≤ 1; exact zero_le_one⟩
  have hul : Tendsto u atTop (nhds l) := (strictFirstCone_tendsto_iff u l).2
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ), tendsto_const_nhds⟩
  have hnot_l : ¬ ((0 : StrictFirstCone) ≤ l) := by
    rintro (heq | ⟨hlt, _⟩)
    · have hy := congrArg StrictFirstCone.y heq; change (0 : ℝ) = 1 at hy; exact zero_ne_one hy
    · change (0 : ℝ) < 0 at hlt; exact lt_irrefl _ hlt
  exact ⟨StrictFirstCone, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, hreg, hcompat, fun hOC ↦
      hnot_l (hOC.isClosed_le'.mem_of_tendsto (tendsto_const_nhds.prodMk_nhds hul)
        (Eventually.of_forall hu0)), u, l, hu0, hul, hnot_l⟩

@[ext]
private structure DualAlg where
  x : ℝ
  y : ℝ

private instance instZeroDualAlg : Zero DualAlg := ⟨⟨0, 0⟩⟩
private instance instOneDualAlg : One DualAlg := ⟨⟨0, 1⟩⟩
private instance instAddDualAlg : Add DualAlg := ⟨fun a b ↦ ⟨a.x + b.x, a.y + b.y⟩⟩
private instance instNegDualAlg : Neg DualAlg := ⟨fun a ↦ ⟨-a.x, -a.y⟩⟩
private instance instSubDualAlg : Sub DualAlg := ⟨fun a b ↦ ⟨a.x - b.x, a.y - b.y⟩⟩
private instance instMulDualAlg : Mul DualAlg := ⟨fun a b ↦ ⟨a.x * b.y + a.y * b.x, a.y * b.y⟩⟩
private instance instNormDualAlg : Norm DualAlg := ⟨fun a ↦ |a.x| + |a.y|⟩

private instance instAddCommGroupDualAlg : AddCommGroup DualAlg where
  nsmul := nsmulRec; zsmul := zsmulRec
  add_assoc a b c := DualAlg.ext (add_assoc a.x b.x c.x) (add_assoc a.y b.y c.y)
  zero_add a := DualAlg.ext (zero_add a.x) (zero_add a.y)
  add_zero a := DualAlg.ext (add_zero a.x) (add_zero a.y)
  neg_add_cancel a := DualAlg.ext (neg_add_cancel a.x) (neg_add_cancel a.y)
  add_comm a b := DualAlg.ext (add_comm a.x b.x) (add_comm a.y b.y)
  sub_eq_add_neg a b := DualAlg.ext (sub_eq_add_neg a.x b.x) (sub_eq_add_neg a.y b.y)

private instance instCommRingDualAlg : CommRing DualAlg where
  left_distrib a b c := DualAlg.ext
    (by change a.x * (b.y + c.y) + a.y * (b.x + c.x) =
      (a.x * b.y + a.y * b.x) + (a.x * c.y + a.y * c.x); ring)
    (by change a.y * (b.y + c.y) = a.y * b.y + a.y * c.y; ring)
  right_distrib a b c := DualAlg.ext
    (by change (a.x + b.x) * c.y + (a.y + b.y) * c.x =
      (a.x * c.y + a.y * c.x) + (b.x * c.y + b.y * c.x); ring)
    (by change (a.y + b.y) * c.y = a.y * c.y + b.y * c.y; ring)
  zero_mul a := DualAlg.ext (by change 0 * a.y + 0 * a.x = 0; ring) (by change 0 * a.y = 0; ring)
  mul_zero a := DualAlg.ext (by change a.x * 0 + a.y * 0 = 0; ring) (by change a.y * 0 = 0; ring)
  mul_assoc a b c := DualAlg.ext
    (by change (a.x * b.y + a.y * b.x) * c.y + (a.y * b.y) * c.x =
      a.x * (b.y * c.y) + a.y * (b.x * c.y + b.y * c.x); ring)
    (by change (a.y * b.y) * c.y = a.y * (b.y * c.y); ring)
  one_mul a := DualAlg.ext (by change 0 * a.y + 1 * a.x = a.x; ring) (by change 1 * a.y = a.y; ring)
  mul_one a := DualAlg.ext (by change a.x * 1 + a.y * 0 = a.x; ring) (by change a.y * 1 = a.y; ring)
  mul_comm a b := DualAlg.ext
    (by change a.x * b.y + a.y * b.x = b.x * a.y + b.y * a.x; ring)
    (by change a.y * b.y = b.y * a.y; ring)

private instance instMetricSpaceDualAlg : MetricSpace DualAlg where
  dist a b := |a.x - b.x| + |a.y - b.y|
  dist_self a := by simp
  dist_comm a b := by
    rw [abs_sub_comm a.x b.x, abs_sub_comm a.y b.y]
  dist_triangle a b c := by
    linarith [abs_sub_le a.x b.x c.x, abs_sub_le a.y b.y c.y]
  eq_of_dist_eq_zero {a b} h := by
    change |a.x - b.x| + |a.y - b.y| = 0 at h
    exact DualAlg.ext
      (sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm (by linarith [abs_nonneg (a.y - b.y)])
        (abs_nonneg _))))
      (sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm (by linarith [abs_nonneg (a.x - b.x)])
        (abs_nonneg _))))

private instance instNormedRingDualAlg : NormedRing DualAlg where
  __ := instNormDualAlg; __ := instCommRingDualAlg; __ := instMetricSpaceDualAlg
  dist_eq a b := by
    change |a.x - b.x| + |a.y - b.y| = |-a.x + b.x| + |-a.y + b.y|
    rw [show -a.x + b.x = -(a.x - b.x) by ring, show -a.y + b.y = -(a.y - b.y) by ring,
      abs_neg, abs_neg]
  norm_mul_le a b := by
    change |a.x * b.y + a.y * b.x| + |a.y * b.y| ≤ (|a.x| + |a.y|) * (|b.x| + |b.y|)
    have htri : |a.x * b.y + a.y * b.x| ≤ |a.x * b.y| + |a.y * b.x| := abs_add_le _ _
    rw [abs_mul, abs_mul] at htri; rw [abs_mul]
    linarith [mul_nonneg (abs_nonneg a.x) (abs_nonneg b.x)]

private lemma dualAlg_tendsto_iff (v : ℕ → DualAlg) (l : DualAlg) :
    Tendsto v atTop (nhds l) ↔
      Tendsto (fun n ↦ (v n).x) atTop (nhds l.x) ∧
        Tendsto (fun n ↦ (v n).y) atTop (nhds l.y) := by
  simp only [Metric.tendsto_atTop]
  refine ⟨fun h ↦ ⟨fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩, fun ⟨hx, hy⟩ ε hε ↦ ?_⟩
  · obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N, fun n hn ↦ by
      have hlt : |(v n).x - l.x| + |(v n).y - l.y| < ε := hN n hn
      rw [Real.dist_eq]; linarith [abs_nonneg ((v n).y - l.y)]⟩
  · obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N, fun n hn ↦ by
      have hlt : |(v n).x - l.x| + |(v n).y - l.y| < ε := hN n hn
      rw [Real.dist_eq]; linarith [abs_nonneg ((v n).x - l.x)]⟩
  · obtain ⟨N₁, hN₁⟩ := hx (ε / 2) (half_pos hε); obtain ⟨N₂, hN₂⟩ := hy (ε / 2) (half_pos hε)
    exact ⟨max N₁ N₂, fun n hn ↦ by
      have hxlt := hN₁ n (le_trans (le_max_left _ _) hn)
      have hylt := hN₂ n (le_trans (le_max_right _ _) hn)
      rw [Real.dist_eq] at hxlt hylt; change |(v n).x - l.x| + |(v n).y - l.y| < ε; linarith⟩

private instance instCompleteSpaceDualAlg : CompleteSpace DualAlg := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨lx, hlx⟩ :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_lipschitz hu DualAlg.x fun a b ↦ by
    change |a.x - b.x| ≤ |a.x - b.x| + |a.y - b.y|; linarith [abs_nonneg (a.y - b.y)])
  obtain ⟨ly, hly⟩ :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_lipschitz hu DualAlg.y fun a b ↦ by
    change |a.y - b.y| ≤ |a.x - b.x| + |a.y - b.y|; linarith [abs_nonneg (a.x - b.x)])
  exact ⟨⟨lx, ly⟩, (dualAlg_tendsto_iff u ⟨lx, ly⟩).2 ⟨hlx, hly⟩⟩

private instance instPartialOrderDualAlg : PartialOrder DualAlg where
  le p q := p = q ∨ p.y < q.y
  le_refl _ := Or.inl rfl
  le_trans _ _ _ hpq hqr := hpq.elim (fun h ↦ h ▸ hqr)
    (fun h₁ ↦ hqr.elim (fun h ↦ h ▸ Or.inr h₁) (fun h₂ ↦ Or.inr (h₁.trans h₂)))
  le_antisymm _ _ hpq hqp := hpq.elim id fun h₁ ↦
    hqp.elim (fun h ↦ h.symm) fun h₂ ↦ absurd (h₁.trans h₂) (lt_irrefl _)

private instance instIsOrderedAddMonoidDualAlg : IsOrderedAddMonoid DualAlg where
  add_le_add_left _ _ hab c := hab.elim (fun h ↦ h ▸ le_rfl)
    (fun h ↦ Or.inr (add_lt_add_left h c.y))

private instance instPosMulMonoDualAlg : PosMulMono DualAlg where
  mul_le_mul_of_nonneg_left a ha _ _ hbc := by
    rcases ha with h0a | ha
    · rw [← h0a, zero_mul, zero_mul]
    · rcases hbc with rfl | hbc
      · exact le_rfl
      · change (0 : ℝ) < a.y at ha; exact Or.inr (mul_lt_mul_of_pos_left hbc ha)

private instance instMulPosMonoDualAlg : MulPosMono DualAlg where
  mul_le_mul_of_nonneg_right c hc a b hab := by
    rw [mul_comm a c, mul_comm b c]; exact mul_le_mul_of_nonneg_left hab hc

private lemma dualAlg_continuous_x : Continuous DualAlg.x :=
  Metric.continuous_iff.2 fun b ε hε ↦ ⟨ε, hε, fun a ha ↦ by
    change |a.x - b.x| + |a.y - b.y| < ε at ha; rw [Real.dist_eq]
    linarith [abs_nonneg (a.y - b.y)]⟩

private lemma dualAlg_continuous_y : Continuous DualAlg.y :=
  Metric.continuous_iff.2 fun b ε hε ↦ ⟨ε, hε, fun a ha ↦ by
    change |a.x - b.x| + |a.y - b.y| < ε at ha; rw [Real.dist_eq]
    linarith [abs_nonneg (a.x - b.x)]⟩

private lemma dualAlg_continuous_mk {α : Type*} [TopologicalSpace α] {f g : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun a ↦ (⟨f a, g a⟩ : DualAlg) := by
  rw [continuous_iff_continuousAt]
  intro a; rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  filter_upwards [Metric.tendsto_nhds.1 hf.continuousAt (ε / 2) (half_pos hε),
    Metric.tendsto_nhds.1 hg.continuousAt (ε / 2) (half_pos hε)] with a' ha₁ ha₂
  change |f a' - f a| + |g a' - g a| < ε; rw [Real.dist_eq] at ha₁ ha₂; linarith

/-- Counterexample on the two-dimensional partially ordered Banach algebra `DualAlg`
(`(x₁, y₁) * (x₂, y₂) = (x₁ * y₂ + y₁ * x₂, y₁ * y₂)`, `1 = (0, 1)`, `‖(x, y)‖ = |x| + |y|`,
cone `K = {(x, y) | y > 0} ∪ {(0, 0)}`, i.e. `p ≤ q ↔ p = q ∨ p.y < q.y`) showing that
Theorem 3.2 (`\label{t2}`, `main.tex:488`) fails when order-norm compatibility is assumed only on
compact chains of `S` (`∀ C₀ ⊆ S, IsChain (· ≤ ·) C₀ → IsCompact C₀ → IsOrderNormCompatibleOn C₀`)
rather than on all of `S`. -/
theorem erratum_section3_thm32_compact_chain :
    ∃ (E : Type) (_ : NormedRing E) (_ : CompleteSpace E) (_ : PartialOrder E)
      (_ : IsOrderedAddMonoid E) (_ : PosMulMono E) (_ : MulPosMono E)
      (S : Set E) (A B C invOp : E → E),
      let ψ_A : ℝ → ℝ := fun _ ↦ 0
      let ψ_C : ℝ → ℝ := fun _ ↦ 0
      IsClosed S ∧ IsPartiallyBoundedSet S ∧ IsOrderRegular E ∧
      (∀ C₀ ⊆ S, IsChain (· ≤ ·) C₀ → IsCompact C₀ → IsOrderNormCompatibleOn C₀) ∧
      IsPositiveOperatorOn A S ∧ IsPositiveOperatorOn B S ∧
      MonotoneOn A S ∧ MonotoneOn B S ∧ MonotoneOn C S ∧
      IsPartiallyDLipschitzOn ψ_A A S ∧ IsPartiallyDLipschitzOn ψ_C C S ∧
      IsPartiallyCompletelyContinuousOn B S ∧ IsBounded (B '' S) ∧
      MapsTo invOp (B '' S) S ∧ MonotoneOn invOp (B '' S) ∧
      (∀ z ∈ B '' S, A (invOp z) * z + C (invOp z) = invOp z) ∧
      (∀ z ∈ B '' S, ∀ x ∈ S, A x * z + C x = x → x = invOp z) ∧
      (∃ x₀ ∈ S, ∀ y ∈ S, x₀ ≤ A x₀ * B y + C x₀) ∧
      (∀ x ∈ S, ∀ y ∈ S, A x * B y + C x ∈ S) ∧
      (∀ r > 0, setNorm (B '' S) * ψ_A r + ψ_C r < r) ∧
      ¬ ∃ xStar ∈ S, xStar = A xStar * B xStar + C xStar := by
  let u : ℕ → DualAlg := fun n ↦ ⟨(-1 : ℝ) ^ n, 2 - 1 / ((n : ℝ) + 1)⟩
  let pPlus : DualAlg := ⟨1, 2⟩
  let pMinus : DualAlg := ⟨-1, 2⟩
  let S : Set DualAlg := range u ∪ {pPlus, pMinus}
  let A : DualAlg → DualAlg := fun _ ↦ 1
  let C : DualAlg → DualAlg := fun _ ↦ 0
  let B : DualAlg → DualAlg := fun p ↦ ⟨-p.x, 2 - max (2 - p.y) 0 / (1 + max (2 - p.y) 0)⟩
  let invOp : DualAlg → DualAlg := fun z ↦ z
  refine ⟨DualAlg, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, S, A, B, C, invOp, ?_⟩
  intro ψ_A ψ_C
  have hS_x_cases : ∀ p ∈ S, p.x = 1 ∨ p.x = -1 := by
    intro p hp
    rcases hp with ⟨n, rfl⟩ | rfl | rfl
    · change (-1 : ℝ) ^ n = 1 ∨ (-1 : ℝ) ^ n = -1
      induction n with
      | zero => left; simp
      | succ k ih =>
        rcases ih with h | h <;> [right; left] <;> [rw [pow_succ, h, one_mul];
          rw [pow_succ, h, neg_mul_neg, one_mul]]
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hS_x_ne_zero : ∀ p ∈ S, p.x ≠ 0 := fun p hp h0 ↦ by
    rcases hS_x_cases p hp with h | h <;> linarith
  have hS_y_mem : ∀ p ∈ S, 1 ≤ p.y ∧ p.y ≤ 2 := by
    intro p hp
    rcases hp with ⟨n, rfl⟩ | rfl | rfl
    · change 1 ≤ 2 - 1 / ((n : ℝ) + 1) ∧ 2 - 1 / ((n : ℝ) + 1) ≤ 2
      have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
      exact ⟨by linarith, by linarith [show (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) by positivity]⟩
    · exact ⟨by change (1 : ℝ) ≤ 2; norm_num, le_rfl⟩
    · exact ⟨by change (1 : ℝ) ≤ 2; norm_num, le_rfl⟩
  let uEven : ℕ → DualAlg := fun k ↦ u (2 * k)
  let uOdd : ℕ → DualAlg := fun k ↦ u (2 * k + 1)
  have huEven_lim : Tendsto uEven atTop (nhds pPlus) := (dualAlg_tendsto_iff _ _).2
    ⟨by have hx : ∀ k : ℕ, (uEven k).x = 1 := fun k ↦ by
          change (-1 : ℝ) ^ (2 * k) = 1; rw [pow_mul, neg_one_sq, one_pow]
        simp_rw [hx]; exact tendsto_const_nhds,
     by change Tendsto (fun k : ℕ ↦ 2 - 1 / (↑(2 * k) + 1 : ℝ)) atTop (nhds 2)
        simpa only [sub_zero, Function.comp_apply] using (tendsto_const_nhds (x := (2 : ℝ))).sub
          ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
            (tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun k hk ↦ by omega⟩))⟩
  have huOdd_lim : Tendsto uOdd atTop (nhds pMinus) := (dualAlg_tendsto_iff _ _).2
    ⟨by have hx : ∀ k : ℕ, (uOdd k).x = -1 := fun k ↦ by
          change (-1 : ℝ) ^ (2 * k + 1) = -1; rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
        simp_rw [hx]; exact tendsto_const_nhds,
     by change Tendsto (fun k : ℕ ↦ 2 - 1 / (↑(2 * k + 1) + 1 : ℝ)) atTop (nhds 2)
        simpa only [sub_zero, Function.comp_apply] using (tendsto_const_nhds (x := (2 : ℝ))).sub
          ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
            (tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun k hk ↦ by omega⟩))⟩
  have hS_eq : S = insert pPlus (range uEven) ∪ insert pMinus (range uOdd) := by
    ext p; constructor
    · rintro (⟨n, rfl⟩ | rfl | rfl)
      · rcases Nat.mod_two_eq_zero_or_one n with hmod | hmod
        · exact Or.inl (Or.inr ⟨n / 2, by dsimp [uEven]; rw [show 2 * (n / 2) = n by omega]⟩)
        · exact Or.inr (Or.inr ⟨n / 2, by dsimp [uOdd]; rw [show 2 * (n / 2) + 1 = n by omega]⟩)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr (Or.inl rfl)
    · rintro ((rfl | ⟨k, rfl⟩) | (rfl | ⟨k, rfl⟩))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl ⟨2 * k, rfl⟩
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl ⟨2 * k + 1, rfl⟩
  have hS_comp : IsCompact S :=
    hS_eq ▸ huEven_lim.isCompact_insert_range.union huOdd_lim.isCompact_insert_range
  have hS_closed : IsClosed S := hS_comp.isClosed
  have hS_bdd : IsBounded S := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : DualAlg)]
    refine ⟨3, fun p hp ↦ ?_⟩
    rw [mem_closedBall, dist_zero_right]; change |p.x| + |p.y| ≤ 3
    have hx1 : |p.x| = 1 := by
      rcases hS_x_cases p hp with hx | hx <;> rw [hx]
      · exact abs_one
      · rw [abs_neg, abs_one]
    rw [hx1, abs_of_nonneg (by linarith [(hS_y_mem p hp).1])]
    linarith [(hS_y_mem p hp).2]
  have hreg : IsOrderRegular DualAlg := by
    refine ⟨fun v l hmono hlim n ↦ ?_, fun v l hanti hlim n ↦ ?_⟩
    · have hy_mono : Monotone fun k ↦ (v k).y := fun _ _ hab ↦
        (hmono hab).elim (fun e ↦ (congrArg DualAlg.y e).le) le_of_lt
      have hy_lim := ((dualAlg_tendsto_iff v l).1 hlim).2
      rcases (hy_mono.ge_of_tendsto hy_lim n).eq_or_lt with hyeq | hylt
      · have hev : ∀ᶠ k in atTop, v k = v n := eventually_atTop.2 ⟨n, fun k hk ↦
          (hmono hk).elim (fun e ↦ e.symm) fun hlt ↦ by
            have := hy_mono.ge_of_tendsto hy_lim k; linarith [hyeq]⟩
        exact Or.inl (tendsto_nhds_unique
          (Filter.Tendsto.congr' (hev.mono fun _ h ↦ h.symm) tendsto_const_nhds) hlim)
      · exact Or.inr hylt
    · have hy_anti : Antitone fun k ↦ (v k).y := fun _ _ hab ↦
        (hanti hab).elim (fun e ↦ (congrArg DualAlg.y e).le) le_of_lt
      have hy_lim := ((dualAlg_tendsto_iff v l).1 hlim).2
      rcases (hy_anti.le_of_tendsto hy_lim n).eq_or_lt with hyeq | hylt
      · have hev : ∀ᶠ k in atTop, v k = v n := eventually_atTop.2 ⟨n, fun k hk ↦
          (hanti hk).elim id fun hlt ↦ by
            have := hy_anti.le_of_tendsto hy_lim k; linarith [hyeq]⟩
        exact Or.inl (tendsto_nhds_unique hlim
          (Filter.Tendsto.congr' (hev.mono fun _ h ↦ h.symm) tendsto_const_nhds))
      · exact Or.inr hylt
  have hcompat_y2 : ∀ {C₀ : Set DualAlg}, C₀ ⊆ S → IsChain (· ≤ ·) C₀ → IsCompact C₀ →
      ∀ {v : ℕ → DualAlg} {xStar : DualAlg}, (∀ n, v n ∈ C₀) → xStar ∈ C₀ → xStar.y = 2 →
      Tendsto (fun n ↦ (v n).y) atTop (nhds xStar.y) → Tendsto v atTop (nhds xStar) := by
    intro C₀ hC₀S hC₀ hC₀_comp v xStar hvC₀ hxStarC₀ hxStar_y hy_lim
    have hxStar_cases := hS_x_cases xStar (hC₀S hxStarC₀)
    have hx_ev : ∀ᶠ n in atTop, (v n).x = xStar.x := by
      by_contra hnot
      obtain ⟨ψ, hψ_mono, hψ_ne⟩ :=
        Filter.extraction_of_frequently_atTop (Filter.not_eventually.1 hnot)
      have hψ_x : ∀ k, (v (ψ k)).x = -xStar.x := fun k ↦ by
        rcases hS_x_cases (v (ψ k)) (hC₀S (hvC₀ (ψ k))) with h1 | h1 <;>
          rcases hxStar_cases with h2 | h2
        · exfalso; exact hψ_ne k (by rw [h1, h2])
        · rw [h1, h2]; norm_num
        · rw [h1, h2]
        · exfalso; exact hψ_ne k (by rw [h1, h2])
      have hψ_lim : Tendsto (fun k ↦ v (ψ k)) atTop (nhds ⟨-xStar.x, 2⟩) :=
        (dualAlg_tendsto_iff _ _).2 ⟨by simp_rw [hψ_x]; exact tendsto_const_nhds,
          hxStar_y ▸ hy_lim.comp hψ_mono.tendsto_atTop⟩
      have hmem_opp : (⟨-xStar.x, 2⟩ : DualAlg) ∈ C₀ :=
        hC₀_comp.isClosed.mem_of_tendsto hψ_lim (Eventually.of_forall fun k ↦ hvC₀ (ψ k))
      have hne_opp : (⟨-xStar.x, 2⟩ : DualAlg) ≠ xStar := fun heq ↦ by
        have hfx := congrArg DualAlg.x heq; change -xStar.x = xStar.x at hfx
        exact hS_x_ne_zero xStar (hC₀S hxStarC₀) (by linarith)
      rcases hC₀ hmem_opp hxStarC₀ hne_opp with (heq | hlt) | (heq | hlt)
      · exact hne_opp heq
      · change (2 : ℝ) < xStar.y at hlt; linarith
      · exact hne_opp heq.symm
      · change xStar.y < 2 at hlt; linarith
    exact (dualAlg_tendsto_iff _ _).2
      ⟨Filter.Tendsto.congr' (hx_ev.mono fun _ h ↦ h.symm) tendsto_const_nhds, hy_lim⟩
  have hcomp_chain : ∀ C₀ ⊆ S, IsChain (· ≤ ·) C₀ → IsCompact C₀ →
      IsOrderNormCompatibleOn C₀ := by
    intro C₀ hC₀S hC₀ hC₀_comp v xStar hvC₀ hv_mon ⟨φ, hφ, hφ_lim⟩
    have hxStarC₀ : xStar ∈ C₀ :=
      hC₀_comp.isClosed.mem_of_tendsto hφ_lim (Eventually.of_forall fun k ↦ hvC₀ (φ k))
    have hy_mon : Monotone (fun n ↦ (v n).y) ∨ Antitone (fun n ↦ (v n).y) := hv_mon.elim
      (fun h ↦ Or.inl fun _ _ hab ↦ (h hab).elim (fun e ↦ (congrArg DualAlg.y e).le) le_of_lt)
      (fun h ↦ Or.inr fun _ _ hab ↦ (h hab).elim (fun e ↦ (congrArg DualAlg.y e).le) le_of_lt)
    have hy_lim : Tendsto (fun n ↦ (v n).y) atTop (nhds xStar.y) :=
      real_mon_or_anti_subseq (fun n ↦ (v n).y) xStar.y φ hy_mon hφ
        ((dualAlg_tendsto_iff _ _).1 hφ_lim).2
    rcases hC₀S hxStarC₀ with ⟨m, hm⟩ | hpp | hpm
    · subst hm
      let δ : ℝ := 1 / (((m : ℝ) + 1) * ((m : ℝ) + 2))
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hy_lim δ (by positivity)
      have h2_sep : ∀ q : DualAlg, q.y = 2 → δ ≤ q.y - (u m).y := fun q hqy ↦ by
        have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        have h1 : (m : ℝ) + 1 ≤ ((m : ℝ) + 1) * ((m : ℝ) + 2) := by nlinarith
        have h2 := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (m : ℝ) + 1) h1
        dsimp [u, δ] at *; linarith
      have hev : ∀ᶠ n in atTop, v n = u m := eventually_atTop.2 ⟨N, fun n hn ↦ by
        have hdist : |(v n).y - (u m).y| < δ := by simpa only [Real.dist_eq] using hN n hn
        rcases hC₀S (hvC₀ n) with ⟨k, hk⟩ | hvn_pp | hvn_pm
        · rw [← hk] at hdist ⊢
          have hkm : k = m := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have hk1 : (k : ℝ) + 1 ≤ m := by exact_mod_cast hlt
              have hsub : (1 : ℝ) / ((k : ℝ) + 1) - 1 / ((m : ℝ) + 1) =
                  ((m : ℝ) - k) / (((k : ℝ) + 1) * ((m : ℝ) + 1)) := by
                rw [div_sub_div _ _ (by positivity) (by positivity)]; ring
              have hden : ((k : ℝ) + 1) * ((m : ℝ) + 1) ≤ ((m : ℝ) + 1) * ((m : ℝ) + 2) :=
                (mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans_eq (mul_comm _ _)
              have hle : δ ≤ (u m).y - (u k).y := by
                dsimp [u, δ]
                have h1 := one_div_le_one_div_of_le
                  (by positivity : (0 : ℝ) < ((k : ℝ) + 1) * ((m : ℝ) + 1)) hden
                have h2 := div_le_div_of_nonneg_right (by linarith : (1 : ℝ) ≤ (m : ℝ) - k)
                  (by positivity : (0 : ℝ) ≤ ((k : ℝ) + 1) * ((m : ℝ) + 1))
                linarith
              rw [abs_sub_comm] at hdist; linarith [le_abs_self ((u m).y - (u k).y)]
            · have hm1 : (m : ℝ) + 1 ≤ k := by exact_mod_cast hgt
              have h1 := one_div_le_one_div_of_le
                (by positivity : (0 : ℝ) < (m : ℝ) + 2) (by linarith : (m : ℝ) + 2 ≤ (k : ℝ) + 1)
              have hid : (1 : ℝ) / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 2) = δ := by
                dsimp [δ]; rw [div_sub_div _ _ (by positivity) (by positivity)]; ring
              have hle : δ ≤ (u k).y - (u m).y := by dsimp [u]; linarith
              linarith [le_abs_self ((u k).y - (u m).y)]
          rw [hkm]
        · rw [hvn_pp] at hdist; linarith [h2_sep pPlus rfl, le_abs_self (pPlus.y - (u m).y)]
        · rw [hvn_pm] at hdist; linarith [h2_sep pMinus rfl, le_abs_self (pMinus.y - (u m).y)]⟩
      exact Filter.Tendsto.congr' (hev.mono fun _ h ↦ h.symm) tendsto_const_nhds
    · exact hcompat_y2 hC₀S hC₀ hC₀_comp hvC₀ hxStarC₀ (by rw [hpp]) hy_lim
    · exact hcompat_y2 hC₀S hC₀ hC₀_comp hvC₀ hxStarC₀ (by rw [hpm]) hy_lim
  have hB_step_u : ∀ n : ℕ, B (u n) = u (n + 1) := by
    intro n; dsimp [B, u]
    rw [show 2 - (2 - 1 / ((n : ℝ) + 1)) = 1 / ((n : ℝ) + 1) by ring,
      max_eq_left (by positivity : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1))]
    refine DualAlg.ext (by change -((-1 : ℝ) ^ n) = (-1 : ℝ) ^ (n + 1); rw [pow_succ]; ring) ?_
    change 2 - 1 / ((n : ℝ) + 1) / (1 + 1 / ((n : ℝ) + 1)) = 2 - 1 / (((n + 1 : ℕ) : ℝ) + 1)
    rw [show (1 / ((n : ℝ) + 1)) / (1 + 1 / ((n : ℝ) + 1)) = 1 / (((n + 1 : ℕ) : ℝ) + 1) by
      push_cast; field_simp]
  have hB_pPlus : B pPlus = pMinus := DualAlg.ext rfl (by
    change 2 - max (2 - (2 : ℝ)) 0 / (1 + max (2 - 2) 0) = 2
    rw [sub_self, max_self, zero_div, sub_zero])
  have hB_pMinus : B pMinus = pPlus := DualAlg.ext (by change -(-1 : ℝ) = 1; ring) (by
    change 2 - max (2 - (2 : ℝ)) 0 / (1 + max (2 - 2) 0) = 2
    rw [sub_self, max_self, zero_div, sub_zero])
  have hB_maps : MapsTo B S S := fun p hp ↦ by
    rcases hp with ⟨n, rfl⟩ | rfl | rfl
    · rw [hB_step_u]; exact Or.inl ⟨n + 1, rfl⟩
    · rw [hB_pPlus]; exact Or.inr (Or.inr rfl)
    · rw [hB_pMinus]; exact Or.inr (Or.inl rfl)
  have hB_cont : Continuous B := by
    let dFun : DualAlg → ℝ := fun p ↦ max (2 - p.y) 0
    have hd_cont : Continuous dFun :=
      (continuous_const.sub dualAlg_continuous_y).max continuous_const
    exact dualAlg_continuous_mk dualAlg_continuous_x.neg
      (continuous_const.sub (hd_cont.div (continuous_const.add hd_cont) fun p ↦ by
        have : 0 ≤ dFun p := le_max_right _ _; linarith))
  refine ⟨hS_closed, fun _ hCS _ ↦ hS_bdd.subset hCS, hreg, hcomp_chain, ?_, ?_, monotoneOn_const,
    ?_, monotoneOn_const, ?_, ?_, ?_, hS_bdd.subset (image_subset_iff.2 hB_maps),
    fun _ hz ↦ (image_subset_iff.2 hB_maps) hz, monotoneOn_id, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _; exact mem_positiveCone_iff.2 (Or.inr (by change (0 : ℝ) < 1; exact zero_lt_one))
  · intro p _; rw [mem_positiveCone_iff]; refine Or.inr ?_
    change (0 : ℝ) < 2 - max (2 - p.y) 0 / (1 + max (2 - p.y) 0)
    have hd_nn : 0 ≤ max (2 - p.y) 0 := le_max_right _ _
    have hlt : max (2 - p.y) 0 / (1 + max (2 - p.y) 0) < 1 :=
      (div_lt_one (by linarith)).2 (by linarith)
    linarith
  · intro p hp q hq hpq
    rcases hpq with rfl | hlt
    · exact le_rfl
    · refine Or.inr ?_
      change 2 - max (2 - p.y) 0 / (1 + max (2 - p.y) 0) <
        2 - max (2 - q.y) 0 / (1 + max (2 - q.y) 0)
      have hp2 := (hS_y_mem p hp).2; have hq2 := (hS_y_mem q hq).2
      rw [max_eq_left (by linarith : 0 ≤ 2 - p.y), max_eq_left (by linarith : 0 ≤ 2 - q.y)]
      have hdiv : (2 - q.y) / (1 + (2 - q.y)) < (2 - p.y) / (1 + (2 - p.y)) := by
        rw [div_lt_div_iff₀ (by linarith) (by linarith)]
        linarith [show (2 - q.y) * (1 + (2 - p.y)) - (2 - p.y) * (1 + (2 - q.y)) = p.y - q.y by
          ring]
      linarith
  · exact ⟨isDFunction_zero, fun _ _ _ _ _ ↦ by dsimp [A]; rw [sub_self, norm_zero]⟩
  · exact ⟨isDFunction_zero, fun _ _ _ _ _ ↦ by dsimp [C]; rw [sub_self, norm_zero]⟩
  · exact ⟨isPartiallyContinuousOn_of_continuousOn hB_cont.continuousOn, fun C₀ hC₀S _ _ ↦
      hS_comp.of_isClosed_subset isClosed_closure
        (closure_minimal (image_subset_iff.2 fun p hp ↦ hB_maps (hC₀S hp)) hS_closed)⟩
  · intro z _; dsimp [A, C, invOp]; rw [one_mul, add_zero]
  · intro z _ x _ h; dsimp [A, C] at h; rw [one_mul, add_zero] at h; exact h.symm
  · refine ⟨u 0, Or.inl ⟨0, rfl⟩, fun y hy ↦ ?_⟩
    dsimp [A, C]; rw [one_mul, add_zero]; refine Or.inr ?_
    have hy_mem := hS_y_mem y hy
    have hd_nonneg : 0 ≤ max (2 - y.y) 0 := le_max_right _ _
    have hd_le_one : max (2 - y.y) 0 ≤ 1 := max_le (by linarith) zero_le_one
    have hdiv_le : max (2 - y.y) 0 / (1 + max (2 - y.y) 0) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) zero_lt_two]
      linarith
    change 2 - 1 / (((0 : ℕ) : ℝ) + 1) < 2 - max (2 - y.y) 0 / (1 + max (2 - y.y) 0)
    linarith
  · intro _ _ y hy; dsimp [A, C]; rw [one_mul, add_zero]; exact hB_maps hy
  · intro r hr; dsimp [ψ_A, ψ_C]; rw [mul_zero, add_zero]; exact hr
  · rintro ⟨xStar, hxStarS, hfix⟩
    dsimp [A, C] at hfix; rw [one_mul, add_zero] at hfix
    have hfx := congrArg DualAlg.x hfix; change xStar.x = -xStar.x at hfx
    exact hS_x_ne_zero xStar hxStarS (by linarith)

end SectionThreeCounterexamples

section SectionFourCounterexample

/-- Counterexample on the partially ordered Banach algebra `E = C([0, 1], ℝ)` to the literal
non-strict contraction inequality in Section 4 (`Theorem 4.1`, `Corollaries 4.1–4.4`,
`Theorem 4.2`): taking
`(A x)(t) = max 0 (2t - 1) + (1 - |2t - 1|) * max 0 (min 1 (x t))`,
`B = B' = C = D = 0`, `oneSubInv = id`, `ψ_A = id`, `ψ_B = ψ_C = 0`, and `ψ_φ = id`, every
hypothesis of Theorem 4.1 holds — including `IsPartiallyBoundedOn A univ`,
`IsPartiallyBoundedOn B univ`, and `IsPartiallyBoundedOn C univ` — together with both the literal
non-strict bound `M * (ψ_B (ψ_φ (ψ_C r)) + ψ_A r) ≤ r` and the parenthesized non-strict bound
`M * ψ_B (ψ_φ (ψ_C r)) + ψ_A r ≤ r` for all `r > 0`, yet the block matrix system has no fixed
point in `E × E`. -/
theorem erratum_section4_nonstrict_contraction :
    let E := C(Icc (0 : ℝ) 1, ℝ)
    let A : E → E := fun x ↦
      ⟨fun t ↦ max 0 (2 * t.1 - 1) + (1 - |2 * t.1 - 1|) * max 0 (min 1 (x t)), by
        fun_prop⟩
    let B : E → E := fun _ ↦ 0
    let B' : E → E := fun _ ↦ 0
    let C : E → E := fun _ ↦ 0
    let D : E → E := fun _ ↦ 0
    let oneSubInv : E → E := id
    let ψ_A : ℝ → ℝ := id
    let ψ_B : ℝ → ℝ := fun _ ↦ 0
    let ψ_C : ℝ → ℝ := fun _ ↦ 0
    let ψ_φ : ℝ → ℝ := id
    IsOrderRegular E ∧
    IsOrderNormCompatible E ∧
    IsPositiveOperatorOn B univ ∧
    IsPositiveOperatorOn B' univ ∧
    Monotone A ∧ Monotone B ∧ Monotone B' ∧ Monotone C ∧
    IsPartiallyBoundedOn A univ ∧
    IsPartiallyBoundedOn B univ ∧
    IsPartiallyBoundedOn C univ ∧
    IsPartiallyDLipschitzOn ψ_A A univ ∧
    IsPartiallyDLipschitzOn ψ_B B univ ∧
    IsPartiallyDLipschitzOn ψ_C C univ ∧
    (∀ z : E, oneSubInv z - D (oneSubInv z) = z) ∧
    IsPartiallyDLipschitzOn ψ_φ oneSubInv univ ∧
    Monotone (oneSubInv ∘ C) ∧
    IsPartiallyContinuousOn B' univ ∧
    IsPartiallyCompactOn C univ ∧
    IsBounded ((B' ∘ oneSubInv ∘ C) '' univ) ∧
    (∃ x₀ : E, x₀ ≤ A x₀ + (B ∘ oneSubInv ∘ C) x₀ * (B' ∘ oneSubInv ∘ C) x₀) ∧
    (∀ r > 0, setNorm ((B' ∘ oneSubInv ∘ C) '' univ) *
      (ψ_B (ψ_φ (ψ_C r)) + ψ_A r) ≤ r) ∧
    (∀ r > 0, setNorm ((B' ∘ oneSubInv ∘ C) '' univ) *
      ψ_B (ψ_φ (ψ_C r)) + ψ_A r ≤ r) ∧
    ¬ ∃ p : E × E, IsBlockMatrixFixedPt A B B' C D p := by
  intro E A B B' C D oneSubInv ψ_A ψ_B ψ_C ψ_φ
  have hDFun_id : IsDFunction (id : ℝ → ℝ) :=
    ⟨fun _ hr ↦ hr, fun _ _ _ _ hxy ↦ hxy,
      continuous_id.continuousOn.upperSemicontinuousOn, rfl⟩
  have hwt_mem : ∀ t : Icc (0 : ℝ) 1, 0 ≤ 1 - |2 * t.1 - 1| ∧ 1 - |2 * t.1 - 1| ≤ 1 := by
    intro t
    have hle1 : |2 * t.1 - 1| ≤ 1 := abs_le.2 ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
    exact ⟨by linarith, by linarith [abs_nonneg (2 * t.1 - 1)]⟩
  have hA_range : ∀ (x : E) (t : Icc (0 : ℝ) 1), 0 ≤ A x t ∧ A x t ≤ 1 := by
    intro x t
    change 0 ≤ max 0 (2 * t.1 - 1) + (1 - |2 * t.1 - 1|) * max 0 (min 1 (x t)) ∧
      max 0 (2 * t.1 - 1) + (1 - |2 * t.1 - 1|) * max 0 (min 1 (x t)) ≤ 1
    have hcl0 : 0 ≤ max 0 (min 1 (x t)) := le_max_left _ _
    have hcl1 : max 0 (min 1 (x t)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
    have hw0 : 0 ≤ 1 - |2 * t.1 - 1| := (hwt_mem t).1
    refine ⟨add_nonneg (le_max_left _ _) (mul_nonneg hw0 hcl0), ?_⟩
    have hmul : (1 - |2 * t.1 - 1|) * max 0 (min 1 (x t)) ≤ 1 - |2 * t.1 - 1| := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hcl1 hw0
    rcases le_total (2 * t.1 - 1) 0 with hle | hge
    · rw [max_eq_left hle]
      rw [abs_of_nonpos hle] at hmul ⊢
      linarith [t.2.2]
    · rw [max_eq_right hge]
      rw [abs_of_nonneg hge] at hmul ⊢
      linarith
  have hclamp_lip : ∀ u v : ℝ, |max 0 (min 1 u) - max 0 (min 1 v)| ≤ |u - v| := by
    intro u v
    have hmin : |min 1 u - min 1 v| ≤ |u - v| := by
      rw [abs_le]
      rcases le_total 1 u with hu | hu <;> rcases le_total 1 v with hv | hv <;>
        simp only [min_eq_left, min_eq_right, hu, hv] <;>
        exact ⟨by linarith [abs_nonneg (u - v), neg_abs_le (u - v)],
          by linarith [abs_nonneg (u - v), le_abs_self (u - v)]⟩
    rw [max_comm 0 (min 1 u), max_comm 0 (min 1 v)]
    exact (abs_max_sub_max_le_abs (min 1 u) (min 1 v) 0).trans hmin
  refine ⟨?_, isOrderNormCompatible_continuousMap, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun u xStar hmono hlim n t ↦ ?_, fun u xStar hanti hlim n t ↦ ?_⟩
    · have heval : Tendsto (fun k ↦ u k t) atTop (nhds (xStar t)) :=
        ((continuous_eval.comp (continuous_id.prodMk continuous_const)).tendsto xStar).comp hlim
      exact Monotone.ge_of_tendsto (fun _ _ hmk ↦ hmono hmk t) heval n
    · have heval : Tendsto (fun k ↦ u k t) atTop (nhds (xStar t)) :=
        ((continuous_eval.comp (continuous_id.prodMk continuous_const)).tendsto xStar).comp hlim
      exact Antitone.le_of_tendsto (fun _ _ hmk ↦ hanti hmk t) heval n
  · intro _ _; exact mem_positiveCone_iff.2 le_rfl
  · intro _ _; exact mem_positiveCone_iff.2 le_rfl
  · intro x y hxy t
    change max 0 (2 * t.1 - 1) + (1 - |2 * t.1 - 1|) * max 0 (min 1 (x t)) ≤
      max 0 (2 * t.1 - 1) + (1 - |2 * t.1 - 1|) * max 0 (min 1 (y t))
    have hcl : max 0 (min 1 (x t)) ≤ max 0 (min 1 (y t)) :=
      max_le_max_left 0 (min_le_min_left 1 (hxy t))
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hcl (hwt_mem t).1)
  · intro _ _ _; exact le_rfl
  · intro _ _ _; exact le_rfl
  · intro _ _ _; exact le_rfl
  · intro C₀ _ _
    rw [Metric.isBounded_iff_subset_closedBall (0 : E)]
    refine ⟨1, ?_⟩
    rintro _ ⟨x, _, rfl⟩
    rw [mem_closedBall, dist_zero_right]
    refine (ContinuousMap.norm_le _ zero_le_one).2 fun t ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hA_range x t).1]
    exact (hA_range x t).2
  · intro C₀ _ _
    rw [Metric.isBounded_iff_subset_closedBall (0 : E)]
    refine ⟨0, ?_⟩
    rintro _ ⟨_, _, rfl⟩
    simp [B]
  · intro C₀ _ _
    rw [Metric.isBounded_iff_subset_closedBall (0 : E)]
    refine ⟨0, ?_⟩
    rintro _ ⟨_, _, rfl⟩
    simp [C]
  · refine ⟨hDFun_id, fun x _ y _ _ ↦ ?_⟩
    refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun t ↦ ?_
    rw [ContinuousMap.sub_apply, Real.norm_eq_abs]
    have hdiff : A x t - A y t =
        (1 - |2 * t.1 - 1|) * (max 0 (min 1 (x t)) - max 0 (min 1 (y t))) := by
      change (max 0 (2 * t.1 - 1) + (1 - |2 * t.1 - 1|) * max 0 (min 1 (x t))) -
        (max 0 (2 * t.1 - 1) + (1 - |2 * t.1 - 1|) * max 0 (min 1 (y t))) = _
      ring
    rw [hdiff, abs_mul, abs_of_nonneg (hwt_mem t).1]
    calc
      (1 - |2 * t.1 - 1|) * |max 0 (min 1 (x t)) - max 0 (min 1 (y t))|
          ≤ 1 * |x t - y t| :=
        mul_le_mul (hwt_mem t).2 (hclamp_lip (x t) (y t)) (abs_nonneg _) zero_le_one
      _ = ‖(x - y) t‖ := by rw [one_mul, ContinuousMap.sub_apply, Real.norm_eq_abs]
      _ ≤ ‖x - y‖ := (x - y).norm_coe_le_norm t
  · exact ⟨isDFunction_zero, fun _ _ _ _ _ ↦ by simp [B, ψ_B]⟩
  · exact ⟨isDFunction_zero, fun _ _ _ _ _ ↦ by simp [C, ψ_C]⟩
  · intro z; simp [oneSubInv, D]
  · exact ⟨hDFun_id, fun _ _ _ _ _ ↦ by simp [oneSubInv, ψ_φ]⟩
  · intro _ _ _; exact le_rfl
  · intro a _ ε hε; exact ⟨1, zero_lt_one, fun _ _ _ _ ↦ by simpa [B'] using hε⟩
  · intro C₀ _ _
    have hsub : C '' C₀ ⊆ ({0} : Set E) := by
      rintro _ ⟨x, _, rfl⟩; exact mem_singleton 0
    exact isCompact_singleton.of_isClosed_subset isClosed_closure
      (closure_minimal hsub isClosed_singleton)
  · rw [Metric.isBounded_iff_subset_closedBall (0 : E)]
    refine ⟨0, ?_⟩
    rintro _ ⟨_, _, rfl⟩
    simp [B', oneSubInv, C]
  · refine ⟨0, fun t ↦ ?_⟩
    have h0 := (hA_range 0 t).1
    simpa [B, B', C, oneSubInv] using h0
  · intro r hr
    have himg : (B' ∘ oneSubInv ∘ C) '' (univ : Set E) = {0} := by
      ext z
      simp [B', oneSubInv, C]
    rw [himg, setNorm_singleton, norm_zero, zero_mul]
    exact hr.le
  · intro r _
    have himg : (B' ∘ oneSubInv ∘ C) '' (univ : Set E) = {0} := by
      ext z
      simp [B', oneSubInv, C]
    rw [himg, setNorm_singleton, norm_zero, zero_mul, zero_add]
    exact le_rfl
  · rintro ⟨⟨x, y⟩, h1, _⟩
    have hx_eq : ∀ t : Icc (0 : ℝ) 1, x t = A x t := by
      intro t
      have h1' : x = A x := by simpa [B, B'] using h1
      exact congrArg (fun f : E ↦ f t) h1'
    have hx_clamp : ∀ t : Icc (0 : ℝ) 1, max 0 (min 1 (x t)) = x t := by
      intro t
      have h01 := hA_range x t
      rw [← hx_eq t] at h01
      rw [min_eq_right h01.2, max_eq_right h01.1]
    have hx_left : ∀ t : Icc (0 : ℝ) 1, t.1 < 1 / 2 → x t = 0 := by
      intro t ht
      have hle : 2 * t.1 - 1 ≤ 0 := by linarith
      have hpt := hx_eq t
      change x t = max 0 (2 * t.1 - 1) + (1 - |2 * t.1 - 1|) * max 0 (min 1 (x t)) at hpt
      rw [hx_clamp t, max_eq_left hle, abs_of_nonpos hle] at hpt
      have hfac : (1 - 2 * t.1) * x t = 0 := by linarith
      exact (mul_eq_zero.1 hfac).resolve_left (by linarith)
    have hx_right : ∀ t : Icc (0 : ℝ) 1, 1 / 2 < t.1 → x t = 1 := by
      intro t ht
      have hge : 0 ≤ 2 * t.1 - 1 := by linarith
      have hpt := hx_eq t
      change x t = max 0 (2 * t.1 - 1) + (1 - |2 * t.1 - 1|) * max 0 (min 1 (x t)) at hpt
      rw [hx_clamp t, max_eq_right hge, abs_of_nonneg hge] at hpt
      have hfac : (2 * t.1 - 1) * (x t - 1) = 0 := by linarith
      linarith [(mul_eq_zero.1 hfac).resolve_left (by linarith)]
    have hdiv_lim : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 3)) atTop (nhds 0) := by
      have hcomp :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 2)
      refine hcomp.congr fun n ↦ ?_
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_ofNat]
      ring
    let tHalf : Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
    let seqL : ℕ → Icc (0 : ℝ) 1 := fun n ↦
      ⟨1 / 2 - 1 / ((n : ℝ) + 3),
        ⟨by
          have hle : (1 : ℝ) / ((n : ℝ) + 3) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          linarith,
         by
          have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 3) := by positivity
          linarith⟩⟩
    let seqR : ℕ → Icc (0 : ℝ) 1 := fun n ↦
      ⟨1 / 2 + 1 / ((n : ℝ) + 3),
        ⟨by
          have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 3) := by positivity
          linarith,
         by
          have hle : (1 : ℝ) / ((n : ℝ) + 3) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          linarith⟩⟩
    have hseqL_lim : Tendsto seqL atTop (nhds tHalf) := by
      rw [tendsto_subtype_rng]
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub hdiv_lim
    have hseqR_lim : Tendsto seqR atTop (nhds tHalf) := by
      rw [tendsto_subtype_rng]
      simpa only [add_zero] using (tendsto_const_nhds (x := (1 / 2 : ℝ))).add hdiv_lim
    have hxL : Tendsto (fun n ↦ x (seqL n)) atTop (nhds (x tHalf)) :=
      (x.continuous.tendsto tHalf).comp hseqL_lim
    have hxR : Tendsto (fun n ↦ x (seqR n)) atTop (nhds (x tHalf)) :=
      (x.continuous.tendsto tHalf).comp hseqR_lim
    have hL_zero : ∀ n : ℕ, x (seqL n) = 0 := fun n ↦
      hx_left (seqL n) (by
        dsimp [seqL]
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 3) := by positivity
        linarith)
    have hR_one : ∀ n : ℕ, x (seqR n) = 1 := fun n ↦
      hx_right (seqR n) (by
        dsimp [seqR]
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 3) := by positivity
        linarith)
    simp_rw [hL_zero] at hxL
    simp_rw [hR_one] at hxR
    have h0 : x tHalf = 0 := tendsto_nhds_unique hxL tendsto_const_nhds
    have h1' : x tHalf = 1 := tendsto_nhds_unique hxR tendsto_const_nhds
    linarith

open scoped NNReal Classical in
/-- Counterexample on the partially ordered Banach algebra `E = ℝ × ℝ` (pointwise order,
pointwise multiplication, sup norm) showing that literal Corollary 4.3 and
Corollary 4.4 of `arXiv:2301.03336v1` are false without Theorem 4.2's $S$-invariance hypothesis
`∀ x ∈ S, ∀ y ∈ S, A x + T x * T' y ∈ S`: taking `S = {(1, 0), (0, 1)}`,
`A x = if x ∈ S then x else (x.1 + 1, x.2 + 1)`, `C = id`, `D = 0` (`k = 0`, `(I - D)⁻¹ = id`),
`B' p = (max p.1 0, max p.2 0)`,
`B p = ((1 / 4) * min 1 (max p.1 0), (1 / 4) * min 1 (max p.2 0))`, and `quotInv p = (p.2, p.1)`,
every hypothesis of literal Corollaries 4.3 and 4.4 holds — including literal `(iv)`
(`x = A x + T x * T' y, y ∈ S → x ∈ S`), `IsPartiallyBoundedOn B univ`, and the strict contraction
bound — yet the block matrix system has no fixed point `(x, y)` with `x ∈ S`. -/
theorem erratum_section4_cor43_invariance :
    let S : Set (ℝ × ℝ) := {((1 : ℝ), (0 : ℝ)), ((0 : ℝ), (1 : ℝ))}
    let A : ℝ × ℝ → ℝ × ℝ := fun x ↦ if x ∈ S then x else (x.1 + 1, x.2 + 1)
    let C : ℝ × ℝ → ℝ × ℝ := id
    let D : ℝ × ℝ → ℝ × ℝ := fun _ ↦ (0 : ℝ × ℝ)
    let B' : ℝ × ℝ → ℝ × ℝ := fun p ↦ (max p.1 0, max p.2 0)
    let B : ℝ × ℝ → ℝ × ℝ :=
      fun p ↦ ((1 / 4 : ℝ) * min 1 (max p.1 0), (1 / 4 : ℝ) * min 1 (max p.2 0))
    let quotInv : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.2, p.1)
    let ψ_A : ℝ → ℝ := fun _ ↦ 0
    let ψ_B : ℝ → ℝ := fun r ↦ (1 / 4 : ℝ) * r
    let ψ_C : ℝ → ℝ := fun _ ↦ 0
    IsClosed S ∧ IsPartiallyBoundedSet S ∧ S.Nonempty ∧
    IsOrderRegular (ℝ × ℝ) ∧ IsOrderNormCompatible (ℝ × ℝ) ∧
    IsPositiveOperatorOn B univ ∧ IsPositiveOperatorOn B' univ ∧ IsPositiveOperatorOn D univ ∧
    MonotoneOn A S ∧ Monotone B ∧ Monotone B' ∧ MonotoneOn C S ∧ Monotone D ∧
    IsPartiallyBoundedOn A S ∧ IsPartiallyBoundedOn B univ ∧ IsPartiallyBoundedOn C S ∧
    IsPartiallyDLipschitzOn ψ_A A S ∧ IsPartiallyDLipschitzOn ψ_B B univ ∧
      IsPartiallyDLipschitzOn ψ_C C S ∧
    ContractingWith (0 : ℝ≥0) D ∧ MapsTo (id ∘ C) S S ∧
    Continuous B' ∧ IsPartiallyCompletelyContinuousOn B' univ ∧
      IsPartiallyCompactOn C S ∧ IsBounded ((B' ∘ id ∘ C) '' S) ∧
    (∀ x : ℝ × ℝ, ∀ y ∈ S, x = A x + (B ∘ id ∘ C) x * (B' ∘ id ∘ C) y → x ∈ S) ∧
    MapsTo quotInv ((B' ∘ id ∘ C) '' S) S ∧ MonotoneOn quotInv ((B' ∘ id ∘ C) '' S) ∧
    (∀ z ∈ (B' ∘ id ∘ C) '' S, A (quotInv z) + (B ∘ id ∘ C) (quotInv z) * z = quotInv z) ∧
    (∀ z ∈ (B' ∘ id ∘ C) '' S, ∀ x ∈ S, A x + (B ∘ id ∘ C) x * z = x → x = quotInv z) ∧
    (∃ x₀ ∈ S, x₀ ≤ A x₀ + (B ∘ id ∘ C) x₀ * (B' ∘ id ∘ C) x₀) ∧
    (∀ x y : ℝ × ℝ, (∃ l : ℝ × ℝ, l ≤ x ∧ l ≤ y) ∧ (∃ u : ℝ × ℝ, x ≤ u ∧ y ≤ u)) ∧
    (∀ r > 0,
      setNorm ((B' ∘ id ∘ C) '' S) * ψ_B ((1 - ((0 : ℝ≥0) : ℝ))⁻¹ * ψ_C r) + ψ_A r < r) ∧
    ¬ ∃ p : (ℝ × ℝ) × (ℝ × ℝ), p.1 ∈ S ∧ IsBlockMatrixFixedPt A B B' C D p := by
  intro S A C D B' B quotInv ψ_A ψ_B ψ_C
  have hS_fin : S.Finite := (finite_singleton _).insert _
  have hS_eq_of_le : ∀ {x y : ℝ × ℝ}, x ∈ S → y ∈ S → x ≤ y → x = y := by
    intro x y hx hy hle
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · rfl
    · exfalso; exact absurd hle.1 (by norm_num)
    · exfalso; exact absurd hle.2 (by norm_num)
    · rfl
  have hS_eq_of_comp : ∀ {x y : ℝ × ℝ}, x ∈ S → y ∈ S → AreComparable x y → x = y := by
    intro x y hx hy hcomp
    rcases hcomp with hle | hge
    · exact hS_eq_of_le hx hy hle
    · exact (hS_eq_of_le hy hx hge).symm
  have hImg_eq : (B' ∘ id ∘ C) '' S = S := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      rcases hx with rfl | rfl
      · left; simp [B', C]
      · right; simp [B', C]
    · intro hz
      rcases hz with rfl | rfl
      · exact ⟨(1, 0), Or.inl rfl, by simp [B', C]⟩
      · exact ⟨(0, 1), Or.inr rfl, by simp [B', C]⟩
  have hDFun_B : IsDFunction ψ_B := isDFunction_const_mul_id (by norm_num)
  have hclamp_lip : ∀ u v : ℝ, |min 1 (max u 0) - min 1 (max v 0)| ≤ |u - v| := by
    intro u v
    have hmin : ∀ a b : ℝ, |min 1 a - min 1 b| ≤ |a - b| := by
      intro a b
      rw [abs_le]
      rcases le_total 1 a with ha | ha <;> rcases le_total 1 b with hb | hb <;>
        simp only [min_eq_left, min_eq_right, ha, hb] <;>
        exact ⟨by linarith [abs_nonneg (a - b), neg_abs_le (a - b)],
          by linarith [abs_nonneg (a - b), le_abs_self (a - b)]⟩
    exact (hmin (max u 0) (max v 0)).trans (abs_max_sub_max_le_abs u v 0)
  have hB'_cont : Continuous B' :=
    (continuous_fst.max continuous_const).prodMk (continuous_snd.max continuous_const)
  have hcompat : IsOrderNormCompatible (ℝ × ℝ) := by
    intro u xStar _ hmon ⟨φ, hφ, hlim⟩
    exact (real_mon_or_anti_subseq _ _ φ
      (hmon.elim (fun h ↦ Or.inl fun _ _ hab ↦ (h hab).1)
        (fun h ↦ Or.inr fun _ _ hab ↦ (h hab).1))
      hφ ((continuous_fst.tendsto xStar).comp hlim)).prodMk_nhds
      (real_mon_or_anti_subseq _ _ φ
        (hmon.elim (fun h ↦ Or.inl fun _ _ hab ↦ (h hab).2)
          (fun h ↦ Or.inr fun _ _ hab ↦ (h hab).2))
        hφ ((continuous_snd.tendsto xStar).comp hlim))
  refine ⟨hS_fin.isClosed, fun C₀ hC₀ _ ↦ hS_fin.isBounded.subset hC₀, ⟨(1, 0), Or.inl rfl⟩,
    OrderClosedTopology.isOrderRegular, hcompat,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hB'_cont, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p _
    exact mem_positiveCone_iff.2
      ⟨mul_nonneg (by norm_num) (le_min zero_le_one (le_max_right _ _)),
       mul_nonneg (by norm_num) (le_min zero_le_one (le_max_right _ _))⟩
  · intro p _
    exact mem_positiveCone_iff.2 ⟨le_max_right _ _, le_max_right _ _⟩
  · intro _ _
    exact mem_positiveCone_iff.2 le_rfl
  · intro x hx y hy hle
    rw [hS_eq_of_le hx hy hle]
  · intro p q hpq
    exact ⟨mul_le_mul_of_nonneg_left (min_le_min_left 1 (max_le_max_right 0 hpq.1)) (by norm_num),
      mul_le_mul_of_nonneg_left (min_le_min_left 1 (max_le_max_right 0 hpq.2)) (by norm_num)⟩
  · intro p q hpq
    exact ⟨max_le_max_right 0 hpq.1, max_le_max_right 0 hpq.2⟩
  · exact monotone_id.monotoneOn S
  · exact monotone_const
  · intro C₀ hC₀ _
    have hsub : A '' C₀ ⊆ S := by
      rintro _ ⟨x, hx, rfl⟩
      simp [A, hC₀ hx]
    exact hS_fin.isBounded.subset hsub
  · intro C₀ _ _
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ)]
    refine ⟨1 / 4, ?_⟩
    rintro _ ⟨p, _, rfl⟩
    rw [mem_closedBall, dist_zero_right, Prod.norm_def]
    have hbd : ∀ t : ℝ, ‖(1 / 4 : ℝ) * min 1 (max t 0)‖ ≤ 1 / 4 := by
      intro t
      have h0 : 0 ≤ min 1 (max t 0) := le_min zero_le_one (le_max_right _ _)
      have h1 : min 1 (max t 0) ≤ 1 := min_le_left _ _
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by norm_num) h0)]
      nlinarith
    exact max_le (hbd p.1) (hbd p.2)
  · intro C₀ hC₀ _
    exact hS_fin.isBounded.subset (by simpa [C] using hC₀)
  · refine ⟨isDFunction_zero, fun x hx y hy hcomp ↦ ?_⟩
    rw [hS_eq_of_comp hx hy hcomp]
    simp [ψ_A]
  · refine ⟨hDFun_B, fun p _ q _ _ ↦ ?_⟩
    rw [Prod.norm_def]
    have hcoord : ∀ u v : ℝ,
        ‖(1 / 4 : ℝ) * min 1 (max u 0) - (1 / 4 : ℝ) * min 1 (max v 0)‖ ≤
          (1 / 4 : ℝ) * ‖u - v‖ := by
      intro u v
      rw [← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      exact mul_le_mul_of_nonneg_left (hclamp_lip u v) (by norm_num)
    refine max_le ?_ ?_
    · exact (hcoord p.1 q.1).trans
        (mul_le_mul_of_nonneg_left (le_max_left ‖p.1 - q.1‖ ‖p.2 - q.2‖) (by norm_num))
    · exact (hcoord p.2 q.2).trans
        (mul_le_mul_of_nonneg_left (le_max_right ‖p.1 - q.1‖ ‖p.2 - q.2‖) (by norm_num))
  · refine ⟨isDFunction_zero, fun x hx y hy hcomp ↦ ?_⟩
    rw [hS_eq_of_comp hx hy hcomp]
    simp [ψ_C]
  · exact ⟨by norm_num, LipschitzWith.const _⟩
  · intro x hx
    exact hx
  · refine ⟨isPartiallyContinuousOn_of_continuousOn hB'_cont.continuousOn, fun C₀ _ _ hbdd ↦ ?_⟩
    obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ) |>.1 hbdd
    have hB'bdd : IsBounded (B' '' C₀) := by
      rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ)]
      refine ⟨max R 0, ?_⟩
      rintro _ ⟨p, hp, rfl⟩
      have hpR : ‖p‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hR hp
      rw [mem_closedBall, dist_zero_right, Prod.norm_def]
      have h1 : ‖max p.1 0‖ ≤ max R 0 := by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact max_le (((le_abs_self p.1).trans (le_max_left |p.1| |p.2|)).trans
          (by simpa [Prod.norm_def, Real.norm_eq_abs] using hpR) |>.trans (le_max_left R 0))
          (le_max_right R 0)
      have h2 : ‖max p.2 0‖ ≤ max R 0 := by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact max_le (((le_abs_self p.2).trans (le_max_right |p.1| |p.2|)).trans
          (by simpa [Prod.norm_def, Real.norm_eq_abs] using hpR) |>.trans (le_max_left R 0))
          (le_max_right R 0)
      exact max_le h1 h2
    exact hB'bdd.isCompact_closure
  · intro C₀ hC₀ _
    have hfin : (C '' C₀).Finite := hS_fin.subset (by simpa [C] using hC₀)
    rw [hfin.isClosed.closure_eq]
    exact hfin.isCompact
  · rw [hImg_eq]
    exact hS_fin.isBounded
  · intro x y _ heq
    by_contra hx
    have hfst := congrArg Prod.fst heq
    dsimp [A, B, B', C] at hfst
    rw [ite_eq_right_iff.2 fun h ↦ absurd h hx] at hfst
    have hnn : 0 ≤ (1 / 4 : ℝ) * min 1 (max x.1 0) * max y.1 0 :=
      mul_nonneg (mul_nonneg (by norm_num) (le_min zero_le_one (le_max_right _ _)))
        (le_max_right _ _)
    linarith
  · rw [hImg_eq]
    intro z hz
    rcases hz with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  · rw [hImg_eq]
    intro z₁ hz₁ z₂ hz₂ hle
    rw [hS_eq_of_le hz₁ hz₂ hle]
  · rw [hImg_eq]
    intro z hz
    rcases hz with rfl | rfl
    · have hmem : ((0 : ℝ), (1 : ℝ)) ∈ S := Or.inr rfl
      ext <;> simp [A, B, C, quotInv, hmem]
    · have hmem : ((1 : ℝ), (0 : ℝ)) ∈ S := Or.inl rfl
      ext <;> simp [A, B, C, quotInv, hmem]
  · rw [hImg_eq]
    intro z hz x hx heq
    rcases hz with rfl | rfl <;> rcases hx with rfl | rfl
    · exfalso
      have hfst := congrArg Prod.fst heq
      have hmem : ((1 : ℝ), (0 : ℝ)) ∈ S := Or.inl rfl
      simp [A, B, C, hmem] at hfst
    · rfl
    · rfl
    · exfalso
      have hsnd := congrArg Prod.snd heq
      have hmem : ((0 : ℝ), (1 : ℝ)) ∈ S := Or.inr rfl
      simp [A, B, C, hmem] at hsnd
  · refine ⟨(1, 0), Or.inl rfl, ?_⟩
    have hmem : ((1 : ℝ), (0 : ℝ)) ∈ S := Or.inl rfl
    constructor <;> simp [A, B, B', C, hmem]
  · intro x y
    exact ⟨⟨(min x.1 y.1, min x.2 y.2), ⟨min_le_left _ _, min_le_left _ _⟩,
        ⟨min_le_right _ _, min_le_right _ _⟩⟩,
      ⟨(max x.1 y.1, max x.2 y.2), ⟨le_max_left _ _, le_max_left _ _⟩,
        ⟨le_max_right _ _, le_max_right _ _⟩⟩⟩
  · intro r hr
    simpa [ψ_A, ψ_B, ψ_C] using hr
  · rintro ⟨⟨x, y⟩, hxS, h1, h2⟩
    have hyx : y = x := by simpa [C, D] using h2
    subst hyx
    rcases hxS with rfl | rfl
    · have hfst := congrArg Prod.fst h1
      have hmem : ((1 : ℝ), (0 : ℝ)) ∈ S := Or.inl rfl
      simp [A, B, B', hmem] at hfst
    · have hsnd := congrArg Prod.snd h1
      have hmem : ((0 : ℝ), (1 : ℝ)) ∈ S := Or.inr rfl
      simp [A, B, B', hmem] at hsnd

end SectionFourCounterexample

section SectionFiveCounterexamples

/-- Counterexample on `C([0, 1], ℝ)` showing that the denominator `1 - b(t)|x(t)|` written in
`(1.1)`, Definition 5.1, Remark 5.1, and Steps 1–3 vanishes when `b ≡ 1` and `x ≡ 1`. -/
theorem erratum_section5_minus_denominator_vanishes :
    let J := Icc (0 : ℝ) 1
    let b : C(J, ℝ) := ⟨fun _ ↦ 1, continuous_const⟩
    let x : C(J, ℝ) := ⟨fun _ ↦ 1, continuous_const⟩
    ∀ t : J, 1 - b t * |x t| = 0 := by
  intro J b x t
  dsimp [b, x]
  norm_num

/-- Counterexample on `C([0, 1], ℝ)` showing that for `b ≡ 1` and `p ≡ 0` (`k = 0`), the operator
`(C x)(t) = (1 + b(t)|x(t)|)⁻¹ - p(t, (1 + b(t)|x(t)|)⁻¹)` on `C([0, 1], ℝ)` is neither monotone
nor partially compact:
1. `0 ≤ 1` in `C([0, 1], ℝ)`, yet `(C 1)(t) = 1/2 < 1 = (C 0)(t)`;
2. the sequence `x_n(t) = t^n` is a bounded antitone chain in `C([0, 1], ℝ)`, yet `(C x_n)(0) = 1`
   and `(C x_n)(1) = 1/2` while `(C x_n)(t) → 1` for `t < 1`, so `closure (C '' {x_n})` is not
   compact in `C([0, 1], ℝ)`. -/
theorem erratum_section5_C_not_monotone_and_not_compact :
    let b : ℝ → ℝ := fun _ ↦ 1
    let p : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let hb_cont : Continuous b := continuous_const
    let hp_cont : Continuous (Function.uncurry p) := continuous_const
    let C_op := qfdeOpC (T := 1) b p hb_cont (fun _ _ ↦ zero_le_one) hp_cont
    ¬ Monotone C_op ∧ ¬ IsPartiallyCompactOn C_op univ := by
  intro b p hb_cont hp_cont C_op
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  refine ⟨?_, ?_⟩
  · intro hmono
    have hle01 : (0 : C(Icc (0 : ℝ) 1, ℝ)) ≤ (1 : C(Icc (0 : ℝ) 1, ℝ)) := fun t ↦ zero_le_one
    have hpt := hmono hle01 ⟨0, left_mem_Icc.2 h01⟩
    dsimp only [C_op] at hpt
    simp only [ContinuousMap.toFun_eq_coe, qfdeOpC_apply] at hpt
    dsimp [b, p] at hpt
    norm_num at hpt
  · intro hpcomp
    let x : ℕ → C(Icc (0 : ℝ) 1, ℝ) := fun n ↦
      ⟨fun t ↦ t.1 ^ n, continuous_subtype_val.pow n⟩
    have hx_chain : IsChain (· ≤ ·) (range x) := by
      rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ _
      rcases le_total m n with hmn | hnm
      · exact Or.inr fun t ↦ pow_le_pow_of_le_one t.2.1 t.2.2 hmn
      · exact Or.inl fun t ↦ pow_le_pow_of_le_one t.2.1 t.2.2 hnm
    have hcomp : IsCompact (closure (C_op '' range x)) :=
      hpcomp (range x) (subset_univ _) hx_chain
    obtain ⟨fStar, _, φ, hφ_mono, hφ_lim⟩ :=
      hcomp.tendsto_subseq fun n ↦ subset_closure ⟨x n, ⟨n, rfl⟩, rfl⟩
    let ψ : ℕ → ℕ := fun k ↦ φ (k + 1)
    have hψ_mono : StrictMono ψ :=
      hφ_mono.comp (strictMono_nat_of_lt_succ fun _ ↦ Nat.lt_succ_self _)
    have hψ_lim : Tendsto (fun k ↦ C_op (x (ψ k))) atTop (nhds fStar) :=
      hφ_lim.comp (tendsto_add_atTop_nat 1)
    have hf0 : fStar ⟨0, left_mem_Icc.2 h01⟩ = 1 := by
      have h0_lim : Tendsto (fun k ↦ C_op (x (ψ k)) ⟨0, left_mem_Icc.2 h01⟩) atTop
          (nhds (fStar ⟨0, left_mem_Icc.2 h01⟩)) :=
        ((continuous_eval.comp (continuous_id.prodMk continuous_const)).tendsto fStar).comp
          hψ_lim
      have h0_const : ∀ k : ℕ, C_op (x (ψ k)) ⟨0, left_mem_Icc.2 h01⟩ = 1 := by
        intro k
        dsimp only [C_op]
        rw [qfdeOpC_apply]
        dsimp [x, b, p, ψ]
        have hpos : 0 < φ (k + 1) := lt_of_lt_of_le (Nat.zero_lt_succ k) (hφ_mono.id_le (k + 1))
        simp [zero_pow hpos.ne']
      simp_rw [h0_const] at h0_lim
      exact tendsto_nhds_unique h0_lim tendsto_const_nhds
    have hf1 : fStar ⟨1, right_mem_Icc.2 h01⟩ = (1 / 2 : ℝ) := by
      have h1_lim : Tendsto (fun k ↦ C_op (x (ψ k)) ⟨1, right_mem_Icc.2 h01⟩) atTop
          (nhds (fStar ⟨1, right_mem_Icc.2 h01⟩)) :=
        ((continuous_eval.comp (continuous_id.prodMk continuous_const)).tendsto fStar).comp
          hψ_lim
      have h1_const : ∀ k : ℕ, C_op (x (ψ k)) ⟨1, right_mem_Icc.2 h01⟩ = (1 / 2 : ℝ) := by
        intro k
        dsimp only [C_op]
        rw [qfdeOpC_apply]
        dsimp [x, b, p]
        norm_num
      simp_rw [h1_const] at h1_lim
      exact tendsto_nhds_unique h1_lim tendsto_const_nhds
    have hcont := fStar.continuous.tendsto ⟨1, right_mem_Icc.2 h01⟩
    let seq_t : ℕ → Icc (0 : ℝ) 1 := fun n ↦
      ⟨1 - 1 / ((n : ℝ) + 2),
        ⟨by
          have hle1 : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 := by
            rw [div_le_one (by positivity)]; linarith
          linarith,
         by
          have hpos : 0 < (1 : ℝ) / ((n : ℝ) + 2) := by positivity
          linarith⟩⟩
    have hseq_lim : Tendsto seq_t atTop (nhds ⟨1, right_mem_Icc.2 h01⟩) := by
      rw [tendsto_subtype_rng]
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (nhds (1 - 0)) := by
        have hdiv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (nhds 0) := by
          have hcomp :=
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
          refine hcomp.congr fun n ↦ ?_
          simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
          ring
        exact tendsto_const_nhds.sub hdiv
      simpa only [sub_zero] using h1
    have hf_seq_lim : Tendsto (fun n ↦ fStar (seq_t n)) atTop (nhds (1 / 2 : ℝ)) := by
      rw [← hf1]
      exact hcont.comp hseq_lim
    have hf_seq_one : ∀ n : ℕ, fStar (seq_t n) = 1 := by
      intro n
      have h_lim : Tendsto (fun k ↦ C_op (x (ψ k)) (seq_t n)) atTop (nhds (fStar (seq_t n))) :=
        ((continuous_eval.comp (continuous_id.prodMk continuous_const)).tendsto fStar).comp
          hψ_lim
      have h_sub_lim : Tendsto (fun k ↦ C_op (x (ψ k)) (seq_t n)) atTop (nhds 1) := by
        have hlt1 : (seq_t n).1 < 1 := by
          dsimp [seq_t]
          have : 0 < 1 / ((n : ℝ) + 2) := by positivity
          linarith
        have hpow : Tendsto (fun k ↦ (seq_t n).1 ^ ψ k) atTop (nhds 0) :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one (seq_t n).2.1 hlt1).comp hψ_mono.tendsto_atTop
        have hden : Tendsto (fun k ↦ 1 + 1 * |(seq_t n).1 ^ ψ k|) atTop (nhds (1 + 1 * |0|)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.mul hpow.abs)
        simp only [abs_zero, mul_zero, add_zero] at hden
        have hinv := hden.inv₀ one_ne_zero
        dsimp only [C_op]
        simp_rw [qfdeOpC_apply]
        simpa [x, b, p] using hinv
      exact tendsto_nhds_unique h_lim h_sub_lim
    simp_rw [hf_seq_one] at hf_seq_lim
    have hcontr12 := tendsto_const_nhds_iff.1 hf_seq_lim
    norm_num at hcontr12

/-- Counterexample showing that the strict inequality `0 < f_i(t, x) - f_i(t, y)` for `x ≥ y` in
hypothesis `(ℋ₃)` of Section 5 is unsatisfiable at `x = y` for every function `f_i`. -/
theorem erratum_section5_H3_strict_at_diagonal (f : ℝ → ℝ → ℝ) (t x : ℝ) :
    ¬ (0 < f t x - f t x) := by
  simp

/-- Counterexample showing that `k`-contractivity of `p(t, ·)` in `(ℋ₄)` does not imply
`|p(t, u)| ≤ k` (used in Step 2 of Theorem 5.1) without an explicit bound on `|p(t, 0)|`:
for `p(t, u) = 10` (`k = 0`), `p(t, ·)` is a `0`-contraction yet `|p(t, 1)| = 10 > 0`. -/
theorem erratum_section5_p_zero_unbounded :
    let p : ℝ → ℝ → ℝ := fun _ _ ↦ 10
    (∀ t u v : ℝ, |p t u - p t v| ≤ 0 * |u - v|) ∧ ¬ (|p 0 1| ≤ 0) := by
  refine ⟨fun _ _ _ ↦ by simp, ?_⟩
  norm_num

/-- Counterexample showing that the lower-solution initial inequalities `u(0) ≤ x₀` and `v(0) ≤ y₀`
in Definition 5.1 do not imply `(u(0) - f₁(0, u(0))) / f₂(0, v(0)) ≤ (x₀ - f₁(0, x₀)) / f₂(0, y₀)`
when `f₂` increases with `y` in the denominator: for `f₁ ≡ 0`, `f₂(t, y) = 1 + max y 0`,
`u(0) = x₀ = 1`, and `v(0) = 0 ≤ 1 = y₀`, the initial lower-solution quotient is `1 > 1 / 2`. -/
theorem erratum_section5_initial_quotient_denominator :
    let f₁ : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let f₂ : ℝ → ℝ → ℝ := fun _ y ↦ 1 + max y 0
    let u0 : ℝ := 1
    let v0 : ℝ := 0
    let x0 : ℝ := 1
    let y0 : ℝ := 1
    u0 ≤ x0 ∧ v0 ≤ y0 ∧
      ¬ ((u0 - f₁ 0 u0) / f₂ 0 v0 ≤ (x0 - f₁ 0 x0) / f₂ 0 y0) := by
  refine ⟨le_rfl, zero_le_one, ?_⟩
  norm_num

open MeasureTheory intervalIntegral in
/-- Counterexample on `C([0, 1], ℝ)` showing that the converse of Remark 5.1
fails without initial-value uniqueness at `t = 0`: with `T = 1`, `lam = 0`, `b = 0`, `f₁ _ x = x`,
`f₂ _ _ = 1`, `g _ _ = 0`, `p _ _ = 0`, `x₀ = 0`, `y₀ = 1`, `low = (0, 1)` is a lower solution
and `sol = (1, 1)` solves the integral system `(5.3)` yet is not a solution of `(1.1)` since
`sol.1 0 = 1 ≠ 0 = x₀`. -/
theorem erratum_section5_remark51_converse :
    let lam : ℝ := 0
    let b : ℝ → ℝ := fun _ ↦ 0
    let f₁ : ℝ → ℝ → ℝ := fun _ x ↦ x
    let f₂ : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let g : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let p : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let x₀ : ℝ := 0
    let y₀ : ℝ := 1
    (∃ low, IsQFDELowerSolution zero_lt_one lam b f₁ f₂ g p x₀ y₀ low) ∧
    (∃ sol, IsQFDEIntegralSolution zero_lt_one lam b f₁ f₂ g p x₀ y₀ sol ∧
      ¬ IsQFDESolution zero_lt_one lam b f₁ f₂ g p x₀ y₀ sol) := by
  intro lam b f₁ f₂ g p x₀ y₀
  let low : C(Icc (0 : ℝ) 1, ℝ) × C(Icc (0 : ℝ) 1, ℝ) := (0, 1)
  let sol : C(Icc (0 : ℝ) 1, ℝ) × C(Icc (0 : ℝ) 1, ℝ) := (1, 1)
  have hquot : qfdeQuotient (zero_lt_one : (0 : ℝ) < 1).le f₁ f₂ low.1 low.2 = fun _ ↦ 0 :=
    funext fun _ ↦ by rw [qfdeQuotient_apply]; dsimp [f₁, f₂]; rw [sub_self, zero_div]
  refine ⟨⟨low, fun _ ↦ one_ne_zero,
      fun _ ↦ by change 1 + (0 : ℝ) * |(0 : ℝ)| ≠ 0; norm_num,
      ⟨fun _ ↦ 0, continuous_const,
        fun t ↦ by rw [hquot]; exact hasDerivWithinAt_const t.1 (Icc (0 : ℝ) 1) 0,
        fun t ↦ by rw [hquot]; change (0 : ℝ) + 0 * 0 ≤ 0; norm_num⟩,
      fun _ ↦ by change (1 : ℝ) ≤ (1 + 0 * |(0 : ℝ)|)⁻¹ - 0 + 0; norm_num,
      by change (0 : ℝ) ≤ 0; exact le_rfl, by change (1 : ℝ) ≤ 1; exact le_rfl⟩,
    ⟨sol, ⟨one_ne_zero, fun _ ↦ one_ne_zero,
        fun _ ↦ by change 1 + (0 : ℝ) * |(1 : ℝ)| ≠ 0; norm_num, fun t ↦ ?_,
        fun _ ↦ by change (1 : ℝ) = (1 + 0 * |(1 : ℝ)|)⁻¹ - 0 + 0; norm_num⟩, ?_⟩⟩
  · have hfun : (fun s : ℝ ↦
        Real.exp (lam * s) * g s (extendIcc (zero_lt_one : (0 : ℝ) < 1).le sol.2 s)) =
        fun _ ↦ 0 := funext fun _ ↦ mul_zero _
    rw [hfun, intervalIntegral.integral_zero]
    change (1 : ℝ) = 1 + 1 * (((0 - 0) / 1) * Real.exp (-0 * t.1) + Real.exp (-0 * t.1) * 0)
    rw [show ((0 : ℝ) - 0) / 1 = 0 by norm_num, zero_mul, mul_zero, add_zero, mul_zero, add_zero]
  · intro hsol
    have hx0 : sol.1 ⟨0, left_mem_Icc.2 (zero_lt_one : (0 : ℝ) < 1).le⟩ = x₀ := hsol.2.2.2.2.1
    change (1 : ℝ) = 0 at hx0
    exact one_ne_zero hx0

open MeasureTheory intervalIntegral in
/-- Counterexample on `C([0, 1], ℝ)` showing that Theorem 5.1 fails without the
initial compatibility condition `hy₀_compat`: with `T = 1`, `lam = 0`, `b = 0`, `f₁ _ _ = 0`,
`f₂ _ _ = 1`, `g _ _ = 0`, `p _ _ = 0`, `L = 1`, `K = 1`, `k = 0`, `h_bound = 0`, `x₀ = 0`,
`y₀ = 0`, all standing hypotheses and Theorem 5.1 assumptions hold (including lower solution
`(0, 0)` and smallness `L * ((|c| + h_bound) * ‖b_map‖ + 1) ≤ K`), yet `(1.1)` admits no
solution because `y(0) = 1 ≠ 0 = y₀`. -/
theorem erratum_section5_y0_compat :
    let lam : ℝ := 0
    let b : ℝ → ℝ := fun _ ↦ 0
    let f₁ : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let f₂ : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let g : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let p : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let L : ℝ := 1
    let K : ℝ := 1
    let k : ℝ := 0
    let h_bound : ℝ := 0
    let x₀ : ℝ := 0
    let y₀ : ℝ := 0
    let hb : Continuous b := continuous_const
    let b_map : C(Icc (0 : ℝ) 1, ℝ) := ⟨fun t ↦ b t.1, hb.comp continuous_subtype_val⟩
    let c : ℝ := (x₀ - f₁ 0 x₀) / f₂ 0 y₀
    0 ≤ lam ∧
    Continuous b ∧
    (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ b t) ∧
    Continuous (Function.uncurry f₁) ∧
    Continuous (Function.uncurry f₂) ∧
    Continuous (Function.uncurry g) ∧
    Continuous (Function.uncurry p) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ y : ℝ, 0 < f₂ t y) ∧
    0 < L ∧ 0 < K ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ x y : ℝ, x ≥ y →
      0 ≤ f₁ t x - f₁ t y ∧ f₁ t x - f₁ t y ≤ L * (x - y) / (K + (x - y))) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ x y : ℝ, x ≥ y →
      0 ≤ f₂ t x - f₂ t y ∧ f₂ t x - f₂ t y ≤ L * (x - y) / (K + (x - y))) ∧
    0 ≤ k ∧ k < 1 ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ u v : ℝ, |p t u - p t v| ≤ k * |u - v|) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ y : ℝ, 0 ≤ g t y) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, Monotone (g t)) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ y : ℝ, ∫ s in (0 : ℝ)..t, g s y ≤ h_bound) ∧
    IsQFDELowerSolution zero_lt_one lam b f₁ f₂ g p x₀ y₀ (0, 0) ∧
    L * ((|c| + h_bound) * ‖b_map‖ + 1) ≤ K ∧
    ¬ ∃ sol : C(Icc (0 : ℝ) 1, ℝ) × C(Icc (0 : ℝ) 1, ℝ),
      IsQFDESolution zero_lt_one lam b f₁ f₂ g p x₀ y₀ sol := by
  intro lam b f₁ f₂ g p L K k h_bound x₀ y₀ hb b_map c
  have hquot : qfdeQuotient (zero_lt_one : (0 : ℝ) < 1).le f₁ f₂ 0 0 = fun _ ↦ 0 :=
    funext fun _ ↦ by
      have h0 : (0 : C(Icc (0 : ℝ) 1, ℝ)) = ⟨fun _ ↦ 0, continuous_const⟩ :=
        ContinuousMap.ext fun _ ↦ rfl
      rw [qfdeQuotient_apply, h0, extendIcc_const]
      dsimp [f₁, f₂]; rw [sub_zero, div_one]
  refine ⟨le_rfl, hb, fun _ _ ↦ le_rfl, continuous_const, continuous_const, continuous_const,
    continuous_const, fun _ _ _ ↦ zero_lt_one, zero_lt_one, zero_lt_one, ?_, ?_,
    le_rfl, zero_lt_one, ?_, fun _ _ _ ↦ le_rfl, fun _ _ ↦ monotone_const, ?_, ?_, ?_, ?_⟩
  · intro _ _ x y hxy
    refine ⟨by change (0 : ℝ) ≤ 0 - 0; norm_num, ?_⟩
    change (0 : ℝ) - 0 ≤ 1 * (x - y) / (1 + (x - y)); rw [sub_self]
    exact div_nonneg (mul_nonneg zero_le_one (sub_nonneg.2 hxy)) (by linarith)
  · intro _ _ x y hxy
    refine ⟨by change (0 : ℝ) ≤ 1 - 1; norm_num, ?_⟩
    change (1 : ℝ) - 1 ≤ 1 * (x - y) / (1 + (x - y)); rw [sub_self]
    exact div_nonneg (mul_nonneg zero_le_one (sub_nonneg.2 hxy)) (by linarith)
  · intro _ _ u v
    change |(0 : ℝ) - 0| ≤ 0 * |u - v|; rw [sub_self, abs_zero, zero_mul]
  · intro t _ _
    change (∫ _ in (0 : ℝ)..t, (0 : ℝ)) ≤ 0; rw [intervalIntegral.integral_zero]
  · refine ⟨fun _ ↦ one_ne_zero,
      fun _ ↦ by change 1 + (0 : ℝ) * |(0 : ℝ)| ≠ 0; norm_num,
      ⟨fun _ ↦ 0, continuous_const,
        fun t ↦ by rw [hquot]; exact hasDerivWithinAt_const t.1 (Icc (0 : ℝ) 1) 0,
        fun t ↦ by rw [hquot]; change (0 : ℝ) + 0 * 0 ≤ 0; norm_num⟩,
      fun _ ↦ by change (0 : ℝ) ≤ (1 + 0 * |(0 : ℝ)|)⁻¹ - 0 + 0; norm_num,
      by change (0 : ℝ) ≤ 0; exact le_rfl, by change (0 : ℝ) ≤ 0; exact le_rfl⟩
  · have hb0 : b_map = 0 := DFunLike.ext b_map 0 fun _ ↦ rfl
    rw [hb0, norm_zero]
    change (1 : ℝ) * ((|c| + 0) * 0 + 1) ≤ 1; rw [mul_zero, zero_add, mul_one]
  · rintro ⟨sol, hsol⟩
    have hy_eq := hsol.2.2.2.1 ⟨0, left_mem_Icc.2 (zero_lt_one : (0 : ℝ) < 1).le⟩
    have hy_init := hsol.2.2.2.2.2
    dsimp [b, p, y₀] at hy_eq hy_init
    rw [hy_init] at hy_eq
    simp only [zero_mul, add_zero, inv_one, sub_zero] at hy_eq
    exact zero_ne_one hy_eq

end SectionFiveCounterexamples

end Papers.arxiv_2301_03336
