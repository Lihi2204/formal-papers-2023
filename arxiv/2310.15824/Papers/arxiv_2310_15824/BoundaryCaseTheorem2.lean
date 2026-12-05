module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muzaffar M. Rahmatullaev, Bunyod U. Abraev,
   "A new set of Gibbs measures for the SOS model on a Cayley tree", arXiv:2310.15824 (v1),
   https://arxiv.org/abs/2310.15824. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_15824.ThreeStateReduction
public import Papers.arxiv_2310_15824.BoundaryCaseLemma1

/-!
# Boundary Case $b = 0$: Splitting Gibbs Measures, Remark 2, and Witnesses (Theorem 2)

Formalizes Theorem 2 (`\label{thm2}`) and Remark 2 (`\label{rk1}`) in Section 2 (`\label{Res}`) of
Muzaffar M. Rahmatullaev and Bunyod U. Abraev, *"A new set of Gibbs measures for the SOS model on a
Cayley tree"* (`arXiv:2310.15824v1`), lines 342–355:

1. **Non-degeneracy of the tree labeling for $b = 0$ (`exists_non_root_both_labels_b_zero`)**:
   when $a = k$ and $b = 0$, the first $k$ children of the root receive label $\bar{h}$ (`true`)
   and the $(k + 1)$-st child receives label $\bar{l}$ (`false`), so distinct pairs $(h^*, l_2)$
   produce distinct boundary fields and hence distinct splitting Gibbs measures $\mu_{h,l}$.
2. **Theorem 2 (`\label{thm2}`) (`theorem2_of_pos_fixedPoint`,
   `theorem2_boundary_splittingGibbsMeasures`)**: establishes the existence of at least $1$, $2$,
   or $3$ pairwise distinct splitting Gibbs measures in each parameter regime of Lemma 1 for all
   $k \ge 2$ and $c + d = k$, together with an explicit joint non-vacuity witness
   (`theorem2_joint_nonvacuity_witness`) at $(k, c, d, \theta) = (4, 1, 3, 1 / 100)$.
3. **Remark 2 (`\label{rk1}`) (`remark2_distinct_first_eq_solutions`)**: proves that distinct
   solutions $h_1^* \ne h_2^*$ of the first equation $h = k f(h, \theta)$ of System (8) produce
   disjoint families of splitting Gibbs measures $\mu_{(0, h^*), (0, l_2)}$.
4. **Negative-$l_2$ witness (`lemma1_boundary_negative_l2_counterexample`)**: documents at
   $(k, c, d, \theta) = (2, 0, 2, 1/10)$ that all standing assumptions of Lemma 1 and Theorem 2
   hold ($2 \le k$, $c + d = k$, $\theta < \theta_c(2)$, $h^* > 0$, and $c \in (c_1^*, c_2^*)$),
   yielding $3$ real solutions $l_2 \in \mathbb{R}$ of Equation (9), one of which is strictly
   negative, so the count of strictly positive solutions $l_2 > 0$ is not $3$.

## Main declarations

- `Papers.«arxiv-2310.15824».exists_non_root_both_labels_b_zero`
- `Papers.«arxiv-2310.15824».theorem2_of_pos_fixedPoint`
- `Papers.«arxiv-2310.15824».theorem2_boundary_splittingGibbsMeasures`
- `Papers.«arxiv-2310.15824».remark2_distinct_first_eq_solutions`
- `Papers.«arxiv-2310.15824».theorem2_joint_nonvacuity_witness`
- `Papers.«arxiv-2310.15824».lemma1_boundary_negative_l2_counterexample`
-/

@[expose] public section

open SimpleGraph Finset Filter Topology

namespace Papers.arxiv_2310_15824

/-! ### Theorem 2 (`\label{thm2}`), Remark 2 (`\label{rk1}`), and Witnesses -/

section TheoremTwoBoundary

/-- Even when $b = 0$ ($a = k$), on any $(k + 1)$-regular Cayley tree ($k \ge 1$) the labeling
`twoValuedTreeLabel hG root k c true` assigns `true` ($\bar{h}$) to the first $k$ children of
`root` and `false` ($\bar{l}$) to the $(k + 1)$-st child of `root`, so both labels occur on
$V \setminus \{x^0\}$. -/
theorem exists_non_root_both_labels_b_zero {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.IsTree) {k : ℕ} (hk : 1 ≤ k) (hreg : G.IsRegularOfDegree (k + 1)) (root : V)
    (c : ℕ) :
    (∃ xH : V, xH ≠ root ∧ twoValuedTreeLabel hG root k c true xH = true) ∧
      (∃ xL : V, xL ≠ root ∧ twoValuedTreeLabel hG root k c true xL = false) := by
  classical
  have hroot_card : (hG.childrenFinset root root).card = k + 1 :=
    hG.card_childrenFinset_root hreg root
  let e := (hG.childrenFinset root root).equivFin
  let xH := (e.symm ⟨0, by omega⟩).1
  have hxH_child : xH ∈ hG.childrenFinset root root := (e.symm ⟨0, by omega⟩).2
  have hxH_ne : xH ≠ root := ((hG.mem_childrenFinset_iff).mp hxH_child).ne_root
  have hxH_lbl : twoValuedTreeLabel hG root k c true xH = true := by
    rw [twoValuedTreeLabel_of_mem_childrenFinset hG root hxH_child]
    dsimp only [xH]
    simp only [e, twoValuedTreeLabel_root, ↓reduceIte, Subtype.coe_eta, Equiv.apply_symm_apply,
      decide_eq_true_eq]
    omega
  let xL := (e.symm ⟨k, by omega⟩).1
  have hxL_child : xL ∈ hG.childrenFinset root root := (e.symm ⟨k, by omega⟩).2
  have hxL_ne : xL ≠ root := ((hG.mem_childrenFinset_iff).mp hxL_child).ne_root
  have hxL_lbl : twoValuedTreeLabel hG root k c true xL = false := by
    rw [twoValuedTreeLabel_of_mem_childrenFinset hG root hxL_child]
    dsimp only [xL]
    simp only [e, twoValuedTreeLabel_root, ↓reduceIte, Subtype.coe_eta, Equiv.apply_symm_apply,
      decide_eq_false_iff_not, not_lt]
    exact le_rfl
  exact ⟨⟨xH, hxH_ne, hxH_lbl⟩, ⟨xL, hxL_ne, hxL_lbl⟩⟩

/-- **Theorem 2 (`\label{thm2}`, `Abraev_B.U.tex` lines 342–346)** for a fixed positive solution
$h^* > 0$ of $h^* = k f(h^*, \theta)$: for $k \ge 2$, $b = 0$ ($a = k$), and $c + d = k$,
- if $\theta \ge \theta_c(d)$ or $\theta < \theta_c(d)$ and $c \notin [c_1^*, c_2^*]$, there exists
  at least $1$ splitting Gibbs measure $\mu_{(0, h^*), (0, l_2^1)}$;
- if $\theta < \theta_c(d)$ and $c \in \{c_1^*, c_2^*\}$, there exist at least $2$ pairwise distinct
  splitting Gibbs measures $\mu_{(0, h^*), (0, l_2^1)}$ and $\mu_{(0, h^*), (0, l_2^2)}$;
- if $\theta < \theta_c(d)$ and $c \in (c_1^*, c_2^*)$, there exist at least $3$ pairwise distinct
  splitting Gibbs measures $\mu_{(0, h^*), (0, l_2^1)}$, $\mu_{(0, h^*), (0, l_2^2)}$, and
  $\mu_{(0, h^*), (0, l_2^3)}$. -/
theorem theorem2_of_pos_fixedPoint {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.IsTree) {k : ℕ} (hk : 2 ≤ k) (hreg : G.IsRegularOfDegree (k + 1)) (root : V)
    (J β : ℝ) {c d : ℕ} (hcd : c + d = k)
    {h_star : ℝ} (hhs_pos : 0 < h_star)
    (hhs : (k : ℝ) * sosOneDimMap (Real.exp (J * β)) h_star = h_star) :
    let θ := Real.exp (J * β)
    ((thetaC d ≤ θ ∨ (θ < thetaC d ∧
        (c : ℝ) ∉ Set.Icc (criticalC1 θ k d h_star) (criticalC2 θ k d h_star))) →
      ∃ (h₁ : V → SpinState 2 → ℝ) (μ₁ : MeasureTheory.Measure (FullConfig V 2)),
        IsSplittingGibbsMeasure hG 2 root J β h₁ μ₁) ∧
    (θ < thetaC d ∧ (c : ℝ) ∈ ({criticalC1 θ k d h_star, criticalC2 θ k d h_star} : Set ℝ) →
      ∃ (h₁ h₂ : V → SpinState 2 → ℝ) (μ₁ μ₂ : MeasureTheory.Measure (FullConfig V 2)),
        IsSplittingGibbsMeasure hG 2 root J β h₁ μ₁ ∧
        IsSplittingGibbsMeasure hG 2 root J β h₂ μ₂ ∧
        μ₁ ≠ μ₂) ∧
    (θ < thetaC d ∧ (c : ℝ) ∈ Set.Ioo (criticalC1 θ k d h_star) (criticalC2 θ k d h_star) →
      ∃ (h₁ h₂ h₃ : V → SpinState 2 → ℝ) (μ₁ μ₂ μ₃ : MeasureTheory.Measure (FullConfig V 2)),
        IsSplittingGibbsMeasure hG 2 root J β h₁ μ₁ ∧
        IsSplittingGibbsMeasure hG 2 root J β h₂ μ₂ ∧
        IsSplittingGibbsMeasure hG 2 root J β h₃ μ₃ ∧
        μ₁ ≠ μ₂ ∧ μ₁ ≠ μ₃ ∧ μ₂ ≠ μ₃) := by
  dsimp only
  let θ := Real.exp (J * β)
  have hθ : 0 < θ := Real.exp_pos (J * β)
  have hk1 : 1 ≤ k := by omega
  obtain ⟨hxH, hxL⟩ := exists_non_root_both_labels_b_zero hG hk1 hreg root c
  let mkField : ℝ → V → SpinState 2 → ℝ := fun l₂ ↦
    twoValuedTreeField hG root θ k c true
      (fun i : Fin 2 ↦ if i = 0 then 0 else h_star)
      (fun i : Fin 2 ↦ if i = 0 then 0 else l₂)
  have hsat_of_eq9 : ∀ l₂ : ℝ,
      l₂ = (d : ℝ) * sosOneDimMap θ l₂ + (c : ℝ) * h_star / (k : ℝ) →
      SatisfiesBoundaryEq hG 2 root θ (mkField l₂) := by
    intro l₂ hl₂
    have hred := (eq9_iff_solvesReducedTwoStateSystem hk1 hhs l₂).mp hl₂
    have hsys := (solvesTwoStateSystem_invariantSubspaceI_iff θ k 0 c d h_star l₂).mpr hred
    exact twoValuedTreeField_satisfiesBoundaryEq hG root hreg (Nat.add_zero k) hcd true hsys
  have hinj_sgm : ∀ (l₁ l₂ : ℝ),
      SatisfiesBoundaryEq hG 2 root θ (mkField l₁) →
      SatisfiesBoundaryEq hG 2 root θ (mkField l₂) →
      l₁ ≠ l₂ →
      splittingGibbsMeasure hG 2 root J β (mkField l₁) ≠
        splittingGibbsMeasure hG 2 root J β (mkField l₂) := by
    intro l₁ l₂ hs₁ hs₂ hne hμ
    have hinj := (twoValuedTreeField_sgm_injective hG root J β k c true hxH hxL hs₁ hs₂ hμ).2
    have hval := congrFun hinj 1
    simp only [one_ne_zero, ↓reduceIte] at hval
    exact hne hval
  have hcnt := lemma1_eq9_solution_count hθ hk1 hhs_pos (c := c) (d := d)
  refine ⟨?_, ?_, ?_⟩
  · intro hreg1
    have h1 : Set.ncard
        {l₂ : ℝ | l₂ = (d : ℝ) * sosOneDimMap θ l₂ + (c : ℝ) * h_star / (k : ℝ)} = 1 := by
      rw [hcnt]
      rcases hreg1 with hge | ⟨htc, hout⟩
      · change thetaC d ≤ θ at hge
        simp [hge]
      · have hnot_tc : ¬(thetaC d ≤ θ) := not_le.mpr htc
        have hout' : (c : ℝ) < criticalC1 θ k d h_star ∨ criticalC2 θ k d h_star < (c : ℝ) := by
          rw [Set.mem_Icc, not_and_or] at hout
          rcases hout with h1 | h2
          · exact Or.inl (lt_of_not_ge h1)
          · exact Or.inr (lt_of_not_ge h2)
        simp [hnot_tc, hout']
    rw [Set.ncard_eq_one] at h1
    obtain ⟨l₁, hl₁_set⟩ := h1
    have hl₁ : l₁ = (d : ℝ) * sosOneDimMap θ l₁ + (c : ℝ) * h_star / (k : ℝ) := by
      have hmem : l₁ ∈ ({l₁} : Set ℝ) := Set.mem_singleton l₁
      rwa [← hl₁_set] at hmem
    have hsat₁ := hsat_of_eq9 l₁ hl₁
    exact ⟨mkField l₁, splittingGibbsMeasure hG 2 root J β (mkField l₁),
      isSplittingGibbsMeasure_splittingGibbsMeasure hG 2 root J β (mkField l₁) hsat₁⟩
  · rintro ⟨htc, hc_mem⟩
    have hd : 2 ≤ d := two_le_of_lt_thetaC hθ htc
    have hnot_tc : ¬(thetaC d ≤ θ) := not_le.mpr htc
    have hc_or : (c : ℝ) = criticalC1 θ k d h_star ∨ (c : ℝ) = criticalC2 θ k d h_star := by
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hc_mem
    have hne_out : ¬((c : ℝ) < criticalC1 θ k d h_star ∨ criticalC2 θ k d h_star < (c : ℝ)) := by
      have hlt := criticalC1_lt_criticalC2 hθ hk1 hd htc hhs_pos
      push Not
      rcases hc_or with hc1 | hc2 <;> constructor <;> linarith
    simp only [hnot_tc, ↓reduceIte, hne_out, hc_or] at hcnt
    obtain ⟨S, hS_sub, hS_card⟩ :=
      Set.exists_subset_card_eq (s := {l₂ : ℝ |
        l₂ = (d : ℝ) * sosOneDimMap θ l₂ + (c : ℝ) * h_star / (k : ℝ)}) (by rw [hcnt])
    rw [Set.ncard_eq_two] at hS_card
    obtain ⟨l₁, l₂, hne12, rfl⟩ := hS_card
    have hl₁ := hS_sub (by simp : l₁ ∈ ({l₁, l₂} : Set ℝ))
    have hl₂ := hS_sub (by simp : l₂ ∈ ({l₁, l₂} : Set ℝ))
    have hsat₁ := hsat_of_eq9 l₁ hl₁
    have hsat₂ := hsat_of_eq9 l₂ hl₂
    exact ⟨mkField l₁, mkField l₂,
      splittingGibbsMeasure hG 2 root J β (mkField l₁),
      splittingGibbsMeasure hG 2 root J β (mkField l₂),
      isSplittingGibbsMeasure_splittingGibbsMeasure hG 2 root J β (mkField l₁) hsat₁,
      isSplittingGibbsMeasure_splittingGibbsMeasure hG 2 root J β (mkField l₂) hsat₂,
      hinj_sgm l₁ l₂ hsat₁ hsat₂ hne12⟩
  · rintro ⟨htc, hc_mem⟩
    have hnot_tc : ¬(thetaC d ≤ θ) := not_le.mpr htc
    have hne_out : ¬((c : ℝ) < criticalC1 θ k d h_star ∨ criticalC2 θ k d h_star < (c : ℝ)) := by
      push Not; exact ⟨le_of_lt hc_mem.1, le_of_lt hc_mem.2⟩
    have hne_eq : ¬((c : ℝ) = criticalC1 θ k d h_star ∨ (c : ℝ) = criticalC2 θ k d h_star) := by
      push Not; exact ⟨ne_of_gt hc_mem.1, ne_of_lt hc_mem.2⟩
    simp only [hnot_tc, ↓reduceIte, hne_out, hne_eq] at hcnt
    obtain ⟨S, hS_sub, hS_card⟩ :=
      Set.exists_subset_card_eq (s := {l₂ : ℝ |
        l₂ = (d : ℝ) * sosOneDimMap θ l₂ + (c : ℝ) * h_star / (k : ℝ)}) (by rw [hcnt])
    rw [Set.ncard_eq_three] at hS_card
    obtain ⟨l₁, l₂, l₃, hne12, hne13, hne23, rfl⟩ := hS_card
    have hl₁ := hS_sub (by simp : l₁ ∈ ({l₁, l₂, l₃} : Set ℝ))
    have hl₂ := hS_sub (by simp : l₂ ∈ ({l₁, l₂, l₃} : Set ℝ))
    have hl₃ := hS_sub (by simp : l₃ ∈ ({l₁, l₂, l₃} : Set ℝ))
    have hsat₁ := hsat_of_eq9 l₁ hl₁
    have hsat₂ := hsat_of_eq9 l₂ hl₂
    have hsat₃ := hsat_of_eq9 l₃ hl₃
    exact ⟨mkField l₁, mkField l₂, mkField l₃,
      splittingGibbsMeasure hG 2 root J β (mkField l₁),
      splittingGibbsMeasure hG 2 root J β (mkField l₂),
      splittingGibbsMeasure hG 2 root J β (mkField l₃),
      isSplittingGibbsMeasure_splittingGibbsMeasure hG 2 root J β (mkField l₁) hsat₁,
      isSplittingGibbsMeasure_splittingGibbsMeasure hG 2 root J β (mkField l₂) hsat₂,
      isSplittingGibbsMeasure_splittingGibbsMeasure hG 2 root J β (mkField l₃) hsat₃,
      hinj_sgm l₁ l₂ hsat₁ hsat₂ hne12,
      hinj_sgm l₁ l₃ hsat₁ hsat₃ hne13,
      hinj_sgm l₂ l₃ hsat₂ hsat₃ hne23⟩

/-- **Theorem 2 (`\label{thm2}`, `Abraev_B.U.tex` lines 342–346)**: for $k \ge 2$ and $b = 0$
($a = k$, $c + d = k$), the three-state SOS model on a $(k + 1)$-regular Cayley tree admits at
least $1$, $2$, or $3$ pairwise distinct splitting Gibbs measures according to the regimes of
$\theta = \exp(J \beta)$ and $c$ relative to $\theta_c(d)$ and $c_{1,2}^*(\theta)$. -/
theorem theorem2_boundary_splittingGibbsMeasures {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.IsTree) {k : ℕ} (hk : 2 ≤ k) (hreg : G.IsRegularOfDegree (k + 1)) (root : V)
    (J β : ℝ) {c d : ℕ} (hcd : c + d = k) :
    let θ := Real.exp (J * β)
    (∃ (h₁ : V → SpinState 2 → ℝ) (μ₁ : MeasureTheory.Measure (FullConfig V 2)),
      IsSplittingGibbsMeasure hG 2 root J β h₁ μ₁) ∧
    (θ < thetaC d →
      ∃ h_star : ℝ, 0 < h_star ∧ (k : ℝ) * sosOneDimMap θ h_star = h_star ∧
        ((c : ℝ) ∈ ({criticalC1 θ k d h_star, criticalC2 θ k d h_star} : Set ℝ) →
          ∃ (h₁ h₂ : V → SpinState 2 → ℝ) (μ₁ μ₂ : MeasureTheory.Measure (FullConfig V 2)),
            IsSplittingGibbsMeasure hG 2 root J β h₁ μ₁ ∧
            IsSplittingGibbsMeasure hG 2 root J β h₂ μ₂ ∧
            μ₁ ≠ μ₂) ∧
        ((c : ℝ) ∈ Set.Ioo (criticalC1 θ k d h_star) (criticalC2 θ k d h_star) →
          ∃ (h₁ h₂ h₃ : V → SpinState 2 → ℝ) (μ₁ μ₂ μ₃ : MeasureTheory.Measure (FullConfig V 2)),
            IsSplittingGibbsMeasure hG 2 root J β h₁ μ₁ ∧
            IsSplittingGibbsMeasure hG 2 root J β h₂ μ₂ ∧
            IsSplittingGibbsMeasure hG 2 root J β h₃ μ₃ ∧
            μ₁ ≠ μ₂ ∧ μ₁ ≠ μ₃ ∧ μ₂ ≠ μ₃)) := by
  dsimp only
  let θ := Real.exp (J * β)
  have hθ : 0 < θ := Real.exp_pos (J * β)
  have hk1 : 1 ≤ k := by omega
  refine ⟨?_, ?_⟩
  · obtain ⟨hs, hhs⟩ := exists_fixedPoint_k_mul_sosOneDimMap hθ k
    let M := max |Real.log (2 * θ / (θ ^ 2 + 1))| |Real.log (1 / θ)| + 1
    have hM : 0 ≤ M := by
      dsimp only [M]
      linarith [le_max_left |Real.log (2 * θ / (θ ^ 2 + 1))| |Real.log (1 / θ)|,
        abs_nonneg (Real.log (2 * θ / (θ ^ 2 + 1)))]
    let R := (d : ℝ) * M + |(c : ℝ) * hs / (k : ℝ)|
    have hR : 0 ≤ R := by dsimp [R]; positivity
    have hcont : ContinuousOn
        (fun x ↦ (d : ℝ) * sosOneDimMap θ x + (c : ℝ) * hs / (k : ℝ) - x) (Set.Icc (-R) R) :=
      (((continuous_const.mul (continuous_sosOneDimMap hθ)).add continuous_const).sub
        continuous_id).continuousOn
    have h_left : (0 : ℝ) ≤ (d : ℝ) * sosOneDimMap θ (-R) + (c : ℝ) * hs / (k : ℝ) - (-R) := by
      have hb := (abs_le.mp (abs_sosOneDimMap_le hθ (-R))).1
      have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      have : -(d : ℝ) * M ≤ (d : ℝ) * sosOneDimMap θ (-R) := by nlinarith
      have hc_abs := neg_abs_le ((c : ℝ) * hs / (k : ℝ))
      dsimp only [R]
      linarith
    have h_right : (d : ℝ) * sosOneDimMap θ R + (c : ℝ) * hs / (k : ℝ) - R ≤ 0 := by
      have hb := (abs_le.mp (abs_sosOneDimMap_le hθ R)).2
      have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      have : (d : ℝ) * sosOneDimMap θ R ≤ (d : ℝ) * M := by nlinarith
      have hc_abs := le_abs_self ((c : ℝ) * hs / (k : ℝ))
      dsimp only [R]
      linarith
    obtain ⟨l₁, _, hl₁_eq⟩ := intermediate_value_Icc' (by linarith : -R ≤ R)
      hcont (⟨h_right, h_left⟩ : (0 : ℝ) ∈ Set.Icc _ _)
    have hl₁ : l₁ = (d : ℝ) * sosOneDimMap θ l₁ + (c : ℝ) * hs / (k : ℝ) :=
      (sub_eq_zero.mp hl₁_eq).symm
    have hred := (eq9_iff_solvesReducedTwoStateSystem hk1 hhs l₁).mp hl₁
    have hsys := (solvesTwoStateSystem_invariantSubspaceI_iff θ k 0 c d hs l₁).mpr hred
    have hsat₁ := twoValuedTreeField_satisfiesBoundaryEq hG root hreg (Nat.add_zero k) hcd true hsys
    exact ⟨_, splittingGibbsMeasure hG 2 root J β _,
      isSplittingGibbsMeasure_splittingGibbsMeasure hG 2 root J β _ hsat₁⟩
  · intro htc
    have hd : 2 ≤ d := two_le_of_lt_thetaC hθ htc
    obtain ⟨hs, hhs_pos, hhs⟩ :=
      exists_pos_fixedPoint_k_mul_sosOneDimMap hθ (lt_trans htc (thetaC_lt_one hd)) hk1
    have hthm := theorem2_of_pos_fixedPoint hG hk hreg root J β hcd hhs_pos hhs
    exact ⟨hs, hhs_pos, hhs, fun hc2 ↦ hthm.2.1 ⟨htc, hc2⟩, fun hc3 ↦ hthm.2.2 ⟨htc, hc3⟩⟩

/-- **Remark 2 (`\label{rk1}`, `Abraev_B.U.tex` lines 350–352)**: if $h_1^* \ne h_2^*$ are distinct
solutions of the first equation $h = k f(h, \theta)$ of System (8), then for any solutions
$l_1, l_2$ of Equation (9) associated to $h_1^*, h_2^*$, the corresponding splitting Gibbs measures
$\mu_{(0, h_1^*), (0, l_1)}$ and $\mu_{(0, h_2^*), (0, l_2)}$ are distinct. -/
theorem remark2_distinct_first_eq_solutions {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.IsTree) {k : ℕ} (hk : 1 ≤ k) (hreg : G.IsRegularOfDegree (k + 1)) (root : V)
    (J β : ℝ) {c d : ℕ} (hcd : c + d = k)
    {hs₁ hs₂ l₁ l₂ : ℝ} (hne : hs₁ ≠ hs₂)
    (hhs₁ : (k : ℝ) * sosOneDimMap (Real.exp (J * β)) hs₁ = hs₁)
    (hhs₂ : (k : ℝ) * sosOneDimMap (Real.exp (J * β)) hs₂ = hs₂)
    (hl₁ : l₁ = (d : ℝ) * sosOneDimMap (Real.exp (J * β)) l₁ + (c : ℝ) * hs₁ / (k : ℝ))
    (hl₂ : l₂ = (d : ℝ) * sosOneDimMap (Real.exp (J * β)) l₂ + (c : ℝ) * hs₂ / (k : ℝ)) :
    muHL hG root J β k c true
        (fun i : Fin 2 ↦ if i = 0 then 0 else hs₁)
        (fun i : Fin 2 ↦ if i = 0 then 0 else l₁) ≠
      muHL hG root J β k c true
        (fun i : Fin 2 ↦ if i = 0 then 0 else hs₂)
        (fun i : Fin 2 ↦ if i = 0 then 0 else l₂) := by
  obtain ⟨hxH, hxL⟩ := exists_non_root_both_labels_b_zero hG hk hreg root c
  have hsol₁ := (solvesTwoStateSystem_invariantSubspaceI_iff (Real.exp (J * β)) k 0 c d hs₁ l₁).mpr
    ((eq9_iff_solvesReducedTwoStateSystem hk hhs₁ l₁).mp hl₁)
  have hsol₂ := (solvesTwoStateSystem_invariantSubspaceI_iff (Real.exp (J * β)) k 0 c d hs₂ l₂).mpr
    ((eq9_iff_solvesReducedTwoStateSystem hk hhs₂ l₂).mp hl₂)
  intro hμ
  have heq := (muHL_injective hG root hreg J β (Nat.add_zero k) hcd true hxH hxL hsol₁ hsol₂ hμ).1
  have hval := congrFun heq 1
  simp only [one_ne_zero, ↓reduceIte] at hval
  exact hne hval

/-- Joint non-vacuity witness for the 3-measure regime of Theorem 2 (`\label{thm2}`): at $k = 4$,
$c = 1$, $d = 3$ ($b = 0, c + d = 4$), and $\theta = 1 / 100 < \theta_c(3)$, there exists a
positive fixed point $h^* > 0$ of $h = 4 f(h, 1/100)$ such that $c = 1 \in (c_1^*(\theta),
c_2^*(\theta))$, so Equation (9) admits exactly $3$ real solutions. -/
theorem theorem2_joint_nonvacuity_witness :
    let θ : ℝ := 1 / 100
    θ < thetaC 3 ∧
      ∃ h_star : ℝ, 0 < h_star ∧ (4 : ℝ) * sosOneDimMap θ h_star = h_star ∧
        (1 : ℝ) ∈ Set.Ioo (criticalC1 θ 4 3 h_star) (criticalC2 θ 4 3 h_star) ∧
        Set.ncard {l₂ : ℝ | l₂ = (3 : ℝ) * sosOneDimMap θ l₂ + (1 : ℝ) * h_star / (4 : ℝ)} =
          3 := by
  dsimp only
  have hθ : (0 : ℝ) < 1 / 100 := by norm_num
  have hθ₁ : (1 / 100 : ℝ) < 1 := by norm_num
  have htc : (1 / 100 : ℝ) < thetaC 3 := by
    rw [thetaC_def, lt_div_iff₀ (by positivity)]
    have hsqrt_lt : Real.sqrt ((3 : ℝ) ^ 2 + 6 * 3 + 1) < 200 := by
      have hsq : (Real.sqrt ((3 : ℝ) ^ 2 + 6 * 3 + 1)) ^ 2 < 200 ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]
        norm_num
      nlinarith [Real.sqrt_nonneg ((3 : ℝ) ^ 2 + 6 * 3 + 1)]
    norm_num at *
    linarith
  obtain ⟨h_star, hhs_pos, hhs⟩ :=
    exists_pos_fixedPoint_k_mul_sosOneDimMap hθ hθ₁ (by decide : 1 ≤ 4)
  -- Bound x₁ ∈ (1/2, 1) and x₂ ∈ (9000, 10000) via the quadratic Q(x)
  obtain ⟨hx1_pos, hx1_lt_x2, hquad⟩ := rayRoots_properties hθ (by decide : 2 ≤ 3) htc
  have hq_half : 0 < rayQuad (zetaMap (1 / 100)) 3 (1 / 2) := by
    rw [rayQuad_def, zetaMap_def]; norm_num
  have hq_one : rayQuad (zetaMap (1 / 100)) 3 1 < 0 := by
    rw [rayQuad_def, zetaMap_def]; norm_num
  have hq_9000 : rayQuad (zetaMap (1 / 100)) 3 9000 < 0 := by
    rw [rayQuad_def, zetaMap_def]; norm_num
  have hq_10000 : 0 < rayQuad (zetaMap (1 / 100)) 3 10000 := by
    rw [rayQuad_def, zetaMap_def]; norm_num
  rw [hquad (1 / 2)] at hq_half
  rw [hquad 1] at hq_one
  rw [hquad 9000] at hq_9000
  rw [hquad 10000] at hq_10000
  have hx1_lt_one : rayRoot1 (1 / 100) 3 < 1 := by
    by_contra hge; push Not at hge
    have : 0 ≤ (1 - rayRoot1 (1 / 100) 3) * (1 - rayRoot2 (1 / 100) 3) :=
      mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    linarith
  have hhalf_lt_x1 : (1 / 2 : ℝ) < rayRoot1 (1 / 100) 3 := by
    by_contra hle; push Not at hle
    have : (1 / 2 - rayRoot1 (1 / 100) 3) * (1 / 2 - rayRoot2 (1 / 100) 3) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    linarith
  have h9000_lt_x2 : (9000 : ℝ) < rayRoot2 (1 / 100) 3 := by
    by_contra hle; push Not at hle
    have : 0 ≤ (9000 - rayRoot1 (1 / 100) 3) * (9000 - rayRoot2 (1 / 100) 3) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  have hx2_lt_10000 : rayRoot2 (1 / 100) 3 < 10000 := by
    by_contra hge; push Not at hge
    have : (10000 - rayRoot1 (1 / 100) 3) * (10000 - rayRoot2 (1 / 100) 3) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    linarith
  -- Bound criticalEta1 < 2e-10 and criticalEta2 > 2e-8
  have hζ_val : zetaMap (1 / 100) = 10001 / 2 := by rw [zetaMap_def]; norm_num
  have hη1_lt : criticalEta1 (1 / 100) 3 < 2 / 10 ^ 10 := by
    rw [criticalEta1_def, rayG_def, hζ_val]
    have hfrac : (1 + rayRoot1 (1 / 100) 3) / (10001 / 2 + rayRoot1 (1 / 100) 3) < 2 / 5000 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have hpow :
        ((1 + rayRoot1 (1 / 100) 3) / (10001 / 2 + rayRoot1 (1 / 100) 3)) ^ 3 <
          (2 / 5000 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ hfrac (by positivity) (by decide : 3 ≠ 0)
    rw [div_lt_iff₀ hx1_pos]
    nlinarith
  have hη2_gt : (2 / 10 ^ 8 : ℝ) < criticalEta2 (1 / 100) 3 := by
    rw [criticalEta2_def, rayG_def, hζ_val]
    have hfrac :
        (9000 / 16000 : ℝ) < (1 + rayRoot2 (1 / 100) 3) / (10001 / 2 + rayRoot2 (1 / 100) 3) := by
      rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
      linarith
    have hpow :
        (9000 / 16000 : ℝ) ^ 3 <
          ((1 + rayRoot2 (1 / 100) 3) / (10001 / 2 + rayRoot2 (1 / 100) 3)) ^ 3 :=
      pow_lt_pow_left₀ hfrac (by norm_num) (by decide : 3 ≠ 0)
    have hx2_pos : 0 < rayRoot2 (1 / 100) 3 := by linarith
    rw [lt_div_iff₀ hx2_pos]
    nlinarith
  -- Bound exp(h_star / 4) = exp(f(h_star, 1/100)) ∈ (1, 100)
  have hexp_hs :
      1 < Real.exp ((1 : ℝ) * h_star / (4 : ℝ)) ∧
        Real.exp ((1 : ℝ) * h_star / (4 : ℝ)) < 100 := by
    have hdiv : (1 : ℝ) * h_star / (4 : ℝ) = sosOneDimMap (1 / 100) h_star := by linarith
    rw [hdiv]
    have hf0 : 0 < sosOneDimMap (1 / 100) 0 := by
      rw [sosOneDimMap_def, Real.log_pos_iff (by positivity)]
      norm_num
    have hf_pos : 0 < sosOneDimMap (1 / 100) h_star :=
      lt_trans hf0 (strictMono_sosOneDimMap hθ hθ₁ hhs_pos)
    have hf_hi : sosOneDimMap (1 / 100) h_star < Real.log (1 / (1 / 100 : ℝ)) :=
      (sosOneDimMap_bounds_of_lt_one hθ hθ₁ h_star).2
    refine ⟨Real.one_lt_exp_iff.mpr hf_pos, ?_⟩
    have hexp_lt := Real.exp_lt_exp.mpr hf_hi
    rwa [Real.exp_log (by norm_num), show (1 / (1 / 100 : ℝ)) = 100 by norm_num] at hexp_lt
  -- Deduce 1 ∈ (criticalC1, criticalC2)
  obtain ⟨hη1_pos, hη_lt⟩ := criticalEta1_lt_criticalEta2 hθ (by decide : 2 ≤ 3) htc
  have hη2_pos : 0 < criticalEta2 (1 / 100) 3 := lt_trans hη1_pos hη_lt
  have hc1_lt : criticalC1 (1 / 100) 4 3 h_star < 1 := by
    rw [criticalC1_def, div_mul_eq_mul_div, div_lt_iff₀ hhs_pos]
    have hlog_lt :
        Real.log ((2 * (1 / 100 : ℝ) ^ (3 + 1)) / criticalEta2 (1 / 100) 3) <
          (1 : ℝ) * h_star / (4 : ℝ) := by
      rw [Real.log_lt_iff_lt_exp (by positivity)]
      have : (2 * (1 / 100 : ℝ) ^ (3 + 1)) / criticalEta2 (1 / 100) 3 < 1 := by
        rw [div_lt_one hη2_pos]
        norm_num at hη2_gt ⊢
        linarith
      linarith [hexp_hs.1]
    linarith
  have hc2_gt : (1 : ℝ) < criticalC2 (1 / 100) 4 3 h_star := by
    rw [criticalC2_def, div_mul_eq_mul_div, lt_div_iff₀ hhs_pos]
    have hlog_gt :
        (1 : ℝ) * h_star / (4 : ℝ) <
          Real.log ((2 * (1 / 100 : ℝ) ^ (3 + 1)) / criticalEta1 (1 / 100) 3) := by
      rw [Real.lt_log_iff_exp_lt (by positivity)]
      have : (100 : ℝ) < (2 * (1 / 100 : ℝ) ^ (3 + 1)) / criticalEta1 (1 / 100) 3 := by
        rw [lt_div_iff₀ hη1_pos]
        norm_num at hη1_lt ⊢
        linarith
      linarith [hexp_hs.2]
    linarith
  have hcnt := lemma1_eq9_solution_count hθ (by decide : 1 ≤ 4) hhs_pos (c := 1) (d := 3)
  have hnot_tc : ¬(thetaC 3 ≤ (1 / 100 : ℝ)) := not_le.mpr htc
  have hne_out : ¬((1 : ℝ) < criticalC1 (1 / 100) 4 3 h_star ∨
      criticalC2 (1 / 100) 4 3 h_star < (1 : ℝ)) := by
    push Not; exact ⟨le_of_lt hc1_lt, le_of_lt hc2_gt⟩
  have hne_eq : ¬((1 : ℝ) = criticalC1 (1 / 100) 4 3 h_star ∨
      (1 : ℝ) = criticalC2 (1 / 100) 4 3 h_star) := by
    push Not; exact ⟨ne_of_gt hc1_lt, ne_of_lt hc2_gt⟩
  simp only [hnot_tc, ↓reduceIte, hne_out, hne_eq, Nat.cast_one] at hcnt
  exact ⟨htc, h_star, hhs_pos, hhs, ⟨hc1_lt, hc2_gt⟩, hcnt⟩

/-- Concrete integer-parameter witness documenting the sign slip $l_2 > 0$ vs
$l_2 \in \mathbb{R}$ in Lemma 1 (`\label{lem1}`, `Abraev_B.U.tex` line 308): at
$(k, c, d, \theta) = (2, 0, 2, 1/10)$, all standing hypotheses of Lemma 1 and Theorem 2 hold
($2 \le k$, $c + d = k$, $\theta < \theta_c(2) = 1/\sqrt{17}$, and $h^* > 0$ satisfies
$2 f(h^*, \theta) = h^*$) with $c = 0 \in (c_1^*(\theta), c_2^*(\theta))$, so Equation (9) has
$3$ real solutions $l_2 \in \mathbb{R}$, yet one solution $l_2 = \ln(2\theta x_0)$ with
$x_0 \in [1/4, 1/2]$ is strictly negative, hence the number of positive solutions $l_2 > 0$ is
not $3$. -/
theorem lemma1_boundary_negative_l2_counterexample :
    let θ : ℝ := 1 / 10
    (2 : ℕ) ≤ 2 ∧ 0 + 2 = 2 ∧ θ < thetaC 2 ∧
      ∃ h_star : ℝ, 0 < h_star ∧ (2 : ℝ) * sosOneDimMap θ h_star = h_star ∧
        (0 : ℝ) ∈ Set.Ioo (criticalC1 θ 2 2 h_star) (criticalC2 θ 2 2 h_star) ∧
        Set.ncard {l₂ : ℝ |
          l₂ = (2 : ℝ) * sosOneDimMap θ l₂ + (0 : ℝ) * h_star / (2 : ℝ)} = 3 ∧
        (∃ l₂ : ℝ, l₂ < 0 ∧
          l₂ = (2 : ℝ) * sosOneDimMap θ l₂ + (0 : ℝ) * h_star / (2 : ℝ)) ∧
        Set.ncard {l₂ : ℝ | 0 < l₂ ∧
          l₂ = (2 : ℝ) * sosOneDimMap θ l₂ + (0 : ℝ) * h_star / (2 : ℝ)} ≠ 3 := by
  dsimp only
  have hθ : (0 : ℝ) < 1 / 10 := by norm_num
  have hθ₁ : (1 / 10 : ℝ) < 1 := by norm_num
  have htc : (1 / 10 : ℝ) < thetaC 2 := by
    rw [thetaC_def, lt_div_iff₀ (by positivity)]
    have hsqrt_lt : Real.sqrt ((2 : ℝ) ^ 2 + 6 * 2 + 1) < 10 := by
      have hsq : (Real.sqrt ((2 : ℝ) ^ 2 + 6 * 2 + 1)) ^ 2 < 10 ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]
        norm_num
      nlinarith [Real.sqrt_nonneg ((2 : ℝ) ^ 2 + 6 * 2 + 1)]
    norm_num at *
    linarith
  obtain ⟨h_star, hhs_pos, hhs⟩ :=
    exists_pos_fixedPoint_k_mul_sosOneDimMap hθ hθ₁ (by decide : 1 ≤ 2)
  -- Bound x₁ ∈ (1, 11/10) and x₂ ∈ (46, 47) via the quadratic Q(x)
  obtain ⟨hx1_pos, hx1_lt_x2, hquad⟩ := rayRoots_properties hθ (by decide : 2 ≤ 2) htc
  have hq_one : 0 < rayQuad (zetaMap (1 / 10)) 2 1 := by
    rw [rayQuad_def, zetaMap_def]; norm_num
  have hq_mid : rayQuad (zetaMap (1 / 10)) 2 (11 / 10) < 0 := by
    rw [rayQuad_def, zetaMap_def]; norm_num
  have hq_46 : rayQuad (zetaMap (1 / 10)) 2 46 < 0 := by
    rw [rayQuad_def, zetaMap_def]; norm_num
  have hq_47 : 0 < rayQuad (zetaMap (1 / 10)) 2 47 := by
    rw [rayQuad_def, zetaMap_def]; norm_num
  rw [hquad 1] at hq_one
  rw [hquad (11 / 10)] at hq_mid
  rw [hquad 46] at hq_46
  rw [hquad 47] at hq_47
  have hx1_lt_mid : rayRoot1 (1 / 10) 2 < 11 / 10 := by
    by_contra hge; push Not at hge
    have : 0 ≤ (11 / 10 - rayRoot1 (1 / 10) 2) * (11 / 10 - rayRoot2 (1 / 10) 2) :=
      mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    linarith
  have hmid_lt_x2 : (11 / 10 : ℝ) < rayRoot2 (1 / 10) 2 := by
    by_contra hle; push Not at hle
    have : 0 ≤ (11 / 10 - rayRoot1 (1 / 10) 2) * (11 / 10 - rayRoot2 (1 / 10) 2) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  have hone_lt_x1 : (1 : ℝ) < rayRoot1 (1 / 10) 2 := by
    by_contra hle; push Not at hle
    have : (1 - rayRoot1 (1 / 10) 2) * (1 - rayRoot2 (1 / 10) 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    linarith
  have h46_lt_x2 : (46 : ℝ) < rayRoot2 (1 / 10) 2 := by
    by_contra hle; push Not at hle
    have : 0 ≤ (46 - rayRoot1 (1 / 10) 2) * (46 - rayRoot2 (1 / 10) 2) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  have hx2_lt_47 : rayRoot2 (1 / 10) 2 < 47 := by
    by_contra hge; push Not at hge
    have : (47 - rayRoot1 (1 / 10) 2) * (47 - rayRoot2 (1 / 10) 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    linarith
  -- Bound criticalEta1 < 1/500 < criticalEta2
  have hζ_val : zetaMap (1 / 10) = 101 / 2 := by rw [zetaMap_def]; norm_num
  have hη1_lt : criticalEta1 (1 / 10) 2 < 1 / 500 := by
    rw [criticalEta1_def, rayG_def, hζ_val]
    have hfrac : (1 + rayRoot1 (1 / 10) 2) / (101 / 2 + rayRoot1 (1 / 10) 2) < 7 / 172 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have hpow :
        ((1 + rayRoot1 (1 / 10) 2) / (101 / 2 + rayRoot1 (1 / 10) 2)) ^ 2 <
          (7 / 172 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hfrac (by positivity) (by decide : 2 ≠ 0)
    rw [div_lt_iff₀ hx1_pos]
    nlinarith
  have hη2_gt : (1 / 500 : ℝ) < criticalEta2 (1 / 10) 2 := by
    rw [criticalEta2_def, rayG_def, hζ_val]
    have hfrac : (94 / 193 : ℝ) <
        (1 + rayRoot2 (1 / 10) 2) / (101 / 2 + rayRoot2 (1 / 10) 2) := by
      rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
      linarith
    have hpow :
        (94 / 193 : ℝ) ^ 2 <
          ((1 + rayRoot2 (1 / 10) 2) / (101 / 2 + rayRoot2 (1 / 10) 2)) ^ 2 :=
      pow_lt_pow_left₀ hfrac (by norm_num) (by decide : 2 ≠ 0)
    have hx2_pos : 0 < rayRoot2 (1 / 10) 2 := by linarith
    rw [lt_div_iff₀ hx2_pos]
    nlinarith
  -- Deduce 0 ∈ (criticalC1, criticalC2)
  obtain ⟨hη1_pos, hη_lt⟩ := criticalEta1_lt_criticalEta2 hθ (by decide : 2 ≤ 2) htc
  have hη2_pos : 0 < criticalEta2 (1 / 10) 2 := lt_trans hη1_pos hη_lt
  have hc1_lt : criticalC1 (1 / 10) 2 2 h_star < 0 := by
    rw [criticalC1_def]
    refine mul_neg_of_pos_of_neg (div_pos (by norm_num) hhs_pos) ?_
    rw [Real.log_neg_iff (by positivity), div_lt_one hη2_pos]
    norm_num at hη2_gt ⊢
    exact hη2_gt
  have hc2_gt : (0 : ℝ) < criticalC2 (1 / 10) 2 2 h_star := by
    rw [criticalC2_def]
    refine mul_pos (div_pos (by norm_num) hhs_pos) ?_
    rw [Real.log_pos_iff (by positivity), one_lt_div hη1_pos]
    norm_num at hη1_lt ⊢
    exact hη1_lt
  -- Count all real solutions via Lemma 1
  have hcnt := lemma1_eq9_solution_count hθ (by decide : 1 ≤ 2) hhs_pos (c := 0) (d := 2)
  have hnot_tc : ¬(thetaC 2 ≤ (1 / 10 : ℝ)) := not_le.mpr htc
  have hne_out : ¬((0 : ℝ) < criticalC1 (1 / 10) 2 2 h_star ∨
      criticalC2 (1 / 10) 2 2 h_star < (0 : ℝ)) := by
    push Not; exact ⟨le_of_lt hc1_lt, le_of_lt hc2_gt⟩
  have hne_eq : ¬((0 : ℝ) = criticalC1 (1 / 10) 2 2 h_star ∨
      (0 : ℝ) = criticalC2 (1 / 10) 2 2 h_star) := by
    push Not; exact ⟨ne_of_gt hc1_lt, ne_of_lt hc2_gt⟩
  simp only [hnot_tc, ↓reduceIte, hne_out, hne_eq, Nat.cast_zero, Nat.cast_ofNat] at hcnt
  -- Construct a negative solution l₂ < 0 by IVT on x ∈ [1/4, 1/2]
  let φ : ℝ → ℝ := fun x ↦ rayG 2 (zetaMap (1 / 10)) x - (1 / 500) * x
  have hφ_cont : ContinuousOn φ (Set.Icc (1 / 4 : ℝ) (1 / 2)) := by
    refine ContinuousOn.sub ?_ (continuous_const.mul continuous_id).continuousOn
    refine ContinuousOn.pow ?_ 2
    refine ContinuousOn.div (continuous_const.add continuous_id).continuousOn
      (continuous_const.add continuous_id).continuousOn fun x hx ↦ ?_
    rw [hζ_val]
    linarith [hx.1]
  have hφ_lo : 0 ≤ φ (1 / 4) := by
    dsimp only [φ]
    rw [rayG_def, hζ_val]
    norm_num
  have hφ_hi : φ (1 / 2) ≤ 0 := by
    dsimp only [φ]
    rw [rayG_def, hζ_val]
    norm_num
  obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ := intermediate_value_Icc' (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)
    hφ_cont (⟨hφ_hi, hφ_lo⟩ : (0 : ℝ) ∈ Set.Icc _ _)
  have hx₀_pos : 0 < x₀ := by linarith [hx₀_mem.1]
  have hx₀_ray : (1 / 500 : ℝ) * x₀ = rayG 2 (zetaMap (1 / 10)) x₀ := by
    dsimp only [φ] at hx₀_eq
    linarith
  let l₂ := Real.log (2 * (1 / 10) * x₀)
  have hl₂_neg : l₂ < 0 := by
    dsimp only [l₂]
    rw [Real.log_neg_iff (by positivity)]
    linarith [hx₀_mem.2]
  have hl₂_mem : l₂ = (2 : ℝ) * sosOneDimMap (1 / 10) l₂ + (0 : ℝ) * h_star / (2 : ℝ) := by
    have heq9 := eq9_iff_rayEq hθ 2 0 2 h_star l₂
    simp only [Nat.cast_zero, Nat.cast_ofNat] at heq9
    rw [heq9]
    have hexp : Real.exp l₂ / (2 * (1 / 10)) = x₀ := by
      dsimp only [l₂]
      rw [Real.exp_log (by positivity)]
      ring
    have heta : etaParam (1 / 10) 2 0 2 h_star = 1 / 500 := by
      change (2 * (1 / 10 : ℝ) ^ (2 + 1)) /
          Real.exp (((0 : ℕ) : ℝ) * h_star / ((2 : ℕ) : ℝ)) = 1 / 500
      norm_num
    rw [hexp, heta]
    exact hx₀_ray
  -- Show the positive-solution subset is a strict subset of S, hence ncard ≠ 3
  let S : Set ℝ := {l | l = (2 : ℝ) * sosOneDimMap (1 / 10) l + (0 : ℝ) * h_star / (2 : ℝ)}
  let Spos : Set ℝ :=
    {l | 0 < l ∧ l = (2 : ℝ) * sosOneDimMap (1 / 10) l + (0 : ℝ) * h_star / (2 : ℝ)}
  have hS_fin : S.Finite := Set.finite_of_ncard_ne_zero (by dsimp only [S]; rw [hcnt]; decide)
  have hS_ssub : Spos ⊂ S := by
    refine ssubset_iff_subset_ne.mpr ⟨fun _ hx ↦ hx.2, fun heq ↦ ?_⟩
    have hl₂_pos : l₂ ∈ Spos := heq ▸ hl₂_mem
    exact not_lt_of_gt hl₂_neg hl₂_pos.1
  have hSpos_ne : Spos.ncard ≠ 3 := by
    have hlt : Spos.ncard < S.ncard := Set.ncard_lt_ncard hS_ssub hS_fin
    rw [show S.ncard = 3 from hcnt] at hlt
    omega
  exact ⟨le_rfl, rfl, htc, h_star, hhs_pos, hhs, ⟨hc1_lt, hc2_gt⟩, hcnt,
    ⟨l₂, hl₂_neg, hl₂_mem⟩, hSpos_ne⟩

end TheoremTwoBoundary

end Papers.arxiv_2310_15824
