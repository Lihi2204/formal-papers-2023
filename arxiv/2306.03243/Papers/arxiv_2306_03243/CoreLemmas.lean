module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nazanin Hasheminejad, Pouria Ramazi,
   "Equilibration of Coordinating Imitation and Best-Response Dynamics", arXiv:2306.03243 (v3),
   https://arxiv.org/abs/2306.03243v3, DOI: https://doi.org/10.1109/LCSYS.2023.3292049. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_03243.Model

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith

/-!
# Symmetries, Impossibility of Opposing Switches, and Eventual Periodicity

This file establishes strategy-swap symmetry, graph-isomorphism transport, Appendix Lemma
`lem_impossible`, and Lemma `lem_periodic_activation_seq` for `arXiv:2306.03243v3`.

## Main declarations

- `utility_swap`, `updateAgent_swap`, `trajectory_swap`: invariance under swapping strategies
  $\mathtt{A} \leftrightarrow \mathtt{B}$.
- `utility_iso`, `updateAgent_iso`, `trajectory_iso`, `equilibrates_of_iso`: transport of the
  dynamics across graph isomorphisms `G ≃g H`.
- `not_tendToSwitch_of_tendToSwitch_deg_le_two`, `lem_impossible`: Appendix Lemma
  `lem_impossible` (`main.tex:678-686`).
- `exists_persistent_eventuallyPeriodic_after`, `lem_periodic_activation_seq`: Lemma
  `lem_periodic_activation_seq` (`main.tex:462-464`).

## Source correspondence

Formalizes Lemma `lem_periodic_activation_seq` (`main.tex:462-464`) and Appendix Lemma
`lem_impossible` (`main.tex:678-686`) of `arXiv:2306.03243v3`.

## Formalization Notes

None in the declarations of this file.
-/

public section

namespace Papers.arxiv_2306_03243

/-! ### Strategy-swap symmetry -/

theorem utility_swap {V : Type*} [Fintype V] (G : SimpleGraph V)
    (π : V → Matrix Strategy Strategy ℝ) (i : V) (x : V → Strategy) :
    utility G (fun v ↦ Strategy.swapMatrix (π v)) i (Strategy.other ∘ x) = utility G π i x := by
  classical
  rw [utility_eq_sum_neighborFinset, utility_eq_sum_neighborFinset]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp

theorem imitatorPrefers_swap {V : Type*} [Fintype V] (G : SimpleGraph V)
    (π : V → Matrix Strategy Strategy ℝ) (i : V) (x : V → Strategy) (s : Strategy) :
    ImitatorPrefers G (fun v ↦ Strategy.swapMatrix (π v)) i (Strategy.other ∘ x) s.other ↔
      ImitatorPrefers G π i x s := by
  simp only [imitatorPrefers_iff, Function.comp_apply, Strategy.other_other, utility_swap,
    Strategy.other_injective.eq_iff, Strategy.other_eq_iff]

theorem updateAgent_swap {V : Type*} [Fintype V] (G : SimpleGraph V)
    (π : V → Matrix Strategy Strategy ℝ) (rule : V → UpdateRule) (i : V) (x : V → Strategy) :
    updateAgent G (fun v ↦ Strategy.swapMatrix (π v)) rule i (Strategy.other ∘ x) =
      (updateAgent G π rule i x).other := by
  classical
  cases hr : rule i with
  | bestResponder =>
    have hupd : Function.update (Strategy.other ∘ x) i (x i) =
        Strategy.other ∘ Function.update x i (x i).other := by
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    by_cases hsw : updateAgent G π rule i x = x i
    · have hnot : ¬ updateAgent G π rule i x ≠ x i := not_not.mpr hsw
      rw [updateAgent_bestResponder_ne_iff G π rule hr] at hnot
      have hnot' : ¬ updateAgent G (fun v ↦ Strategy.swapMatrix (π v)) rule i
          (Strategy.other ∘ x) ≠ (Strategy.other ∘ x) i := by
        rw [updateAgent_bestResponder_ne_iff G _ rule hr]
        simpa [Function.comp_apply, Strategy.other_other, hupd, utility_swap] using hnot
      rw [not_not.mp hnot', hsw]
      rfl
    · have hlt := (updateAgent_bestResponder_ne_iff G π rule hr x).mp hsw
      have hsw' : updateAgent G (fun v ↦ Strategy.swapMatrix (π v)) rule i
          (Strategy.other ∘ x) ≠ (Strategy.other ∘ x) i := by
        rw [updateAgent_bestResponder_ne_iff G _ rule hr]
        simpa [Function.comp_apply, Strategy.other_other, hupd, utility_swap] using hlt
      rw [Strategy.ne_iff_eq_other.mp hsw, Strategy.ne_iff_eq_other.mp hsw']
      simp
  | imitator =>
    by_cases hsw : updateAgent G π rule i x = x i
    · have hnot : ¬ ImitatorPrefers G π i x (x i).other := by
        rw [← updateAgent_imitator_ne_iff G π rule hr]
        exact not_not.mpr hsw
      have hnot' : ¬ updateAgent G (fun v ↦ Strategy.swapMatrix (π v)) rule i
          (Strategy.other ∘ x) ≠ (Strategy.other ∘ x) i := by
        rw [updateAgent_imitator_ne_iff G _ rule hr]
        intro hp
        rw [Function.comp_apply, Strategy.other_other, ← Strategy.other_other (x i),
          imitatorPrefers_swap] at hp
        exact hnot hp
      rw [not_not.mp hnot', hsw]
      rfl
    · have hp := (updateAgent_imitator_ne_iff G π rule hr x).mp hsw
      have hsw' : updateAgent G (fun v ↦ Strategy.swapMatrix (π v)) rule i
          (Strategy.other ∘ x) ≠ (Strategy.other ∘ x) i := by
        rw [updateAgent_imitator_ne_iff G _ rule hr]
        have hswap := (imitatorPrefers_swap G π i x (x i).other).mpr hp
        simpa [Function.comp_apply, Strategy.other_other] using hswap
      rw [Strategy.ne_iff_eq_other.mp hsw, Strategy.ne_iff_eq_other.mp hsw']
      simp

theorem step_swap {V : Type*} [Fintype V] (G : SimpleGraph V)
    (π : V → Matrix Strategy Strategy ℝ) (rule : V → UpdateRule) (i : V) (x : V → Strategy) :
    step G (fun v ↦ Strategy.swapMatrix (π v)) rule i (Strategy.other ∘ x) =
      Strategy.other ∘ step G π rule i x := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [updateAgent_swap]
  · simp [hj]

theorem trajectory_swap {V : Type*} [Fintype V] (G : SimpleGraph V)
    (π : V → Matrix Strategy Strategy ℝ) (rule : V → UpdateRule) (a : ℕ → V)
    (x₀ : V → Strategy) (t : ℕ) :
    trajectory G (fun v ↦ Strategy.swapMatrix (π v)) rule a (Strategy.other ∘ x₀) t =
      Strategy.other ∘ trajectory G π rule a x₀ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [trajectory_succ, trajectory_succ, ih, step_swap]

/-! ### Graph-isomorphism transport -/

theorem utility_iso {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (π : W → Matrix Strategy Strategy ℝ)
    (i : V) (x : W → Strategy) :
    utility G (π ∘ e) i (x ∘ e) = utility H π (e i) x := by
  classical
  rw [utility_eq_sum_neighborFinset, utility_eq_sum_neighborFinset]
  refine Finset.sum_bij (fun j _ ↦ e j) ?_ ?_ ?_ ?_
  · intro j hj
    exact (H.mem_neighborFinset (e i) (e j)).mpr
      (e.map_adj_iff.mpr ((G.mem_neighborFinset i j).mp hj))
  · intro j₁ _ j₂ _ h
    exact e.injective h
  · intro w hw
    refine ⟨e.symm w, (G.mem_neighborFinset i (e.symm w)).mpr ?_, e.apply_symm_apply w⟩
    have hadj : H.Adj (e i) (e (e.symm w)) := by
      simpa using (H.mem_neighborFinset (e i) w).mp hw
    exact e.map_adj_iff.mp hadj
  · intro j _
    rfl

theorem imitatorPrefers_iso {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (π : W → Matrix Strategy Strategy ℝ)
    (i : V) (x : W → Strategy) (s : Strategy) :
    ImitatorPrefers G (π ∘ e) i (x ∘ e) s ↔ ImitatorPrefers H π (e i) x s := by
  rw [imitatorPrefers_iff, imitatorPrefers_iff]
  constructor
  · rintro ⟨j, hj, hxj, hgt⟩
    refine ⟨e j, e.map_adj_iff.mpr hj, hxj, ?_⟩
    intro k hk hxk
    have hk' : G.Adj i (e.symm k) := by
      have : H.Adj (e i) (e (e.symm k)) := by simpa using hk
      exact e.map_adj_iff.mp this
    have hlt := hgt (e.symm k) hk' (by simpa using hxk)
    simpa [utility_iso e] using hlt
  · rintro ⟨j, hj, hxj, hgt⟩
    refine ⟨e.symm j, ?_, by simpa using hxj, ?_⟩
    · have : H.Adj (e i) (e (e.symm j)) := by simpa using hj
      exact e.map_adj_iff.mp this
    · intro k hk hxk
      have hlt := hgt (e k) (e.map_adj_iff.mpr hk) hxk
      simpa [utility_iso e] using hlt

theorem updateAgent_iso {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (π : W → Matrix Strategy Strategy ℝ)
    (rule : W → UpdateRule) (i : V) (x : W → Strategy) :
    updateAgent G (π ∘ e) (rule ∘ e) i (x ∘ e) = updateAgent H π rule (e i) x := by
  classical
  cases hr : rule (e i) with
  | bestResponder =>
    have hr' : (rule ∘ e) i = .bestResponder := hr
    have hupd : Function.update (x ∘ e) i (x (e i)).other =
        (Function.update x (e i) (x (e i)).other) ∘ e := by
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · have hej : e j ≠ e i := fun h ↦ hj (e.injective h)
        simp [hj, hej]
    by_cases hsw : updateAgent H π rule (e i) x = x (e i)
    · have hnot : ¬ updateAgent H π rule (e i) x ≠ x (e i) := not_not.mpr hsw
      rw [updateAgent_bestResponder_ne_iff H π rule hr] at hnot
      have hnot' : ¬ updateAgent G (π ∘ e) (rule ∘ e) i (x ∘ e) ≠ (x ∘ e) i := by
        rw [updateAgent_bestResponder_ne_iff G _ _ hr']
        simpa [Function.comp_apply, hupd, utility_iso e] using hnot
      rw [not_not.mp hnot', hsw]
      rfl
    · have hlt := (updateAgent_bestResponder_ne_iff H π rule hr x).mp hsw
      have hsw' : updateAgent G (π ∘ e) (rule ∘ e) i (x ∘ e) ≠ (x ∘ e) i := by
        rw [updateAgent_bestResponder_ne_iff G _ _ hr']
        simpa [Function.comp_apply, hupd, utility_iso e] using hlt
      rw [Strategy.ne_iff_eq_other.mp hsw, Strategy.ne_iff_eq_other.mp hsw']
      rfl
  | imitator =>
    have hr' : (rule ∘ e) i = .imitator := hr
    by_cases hsw : updateAgent H π rule (e i) x = x (e i)
    · have hnot : ¬ ImitatorPrefers H π (e i) x (x (e i)).other := by
        rw [← updateAgent_imitator_ne_iff H π rule hr]
        exact not_not.mpr hsw
      have hnot' : ¬ updateAgent G (π ∘ e) (rule ∘ e) i (x ∘ e) ≠ (x ∘ e) i := by
        rw [updateAgent_imitator_ne_iff G _ _ hr']
        intro hp
        exact hnot ((imitatorPrefers_iso e π i x (x (e i)).other).mp hp)
      rw [not_not.mp hnot', hsw]
      rfl
    · have hp := (updateAgent_imitator_ne_iff H π rule hr x).mp hsw
      have hsw' : updateAgent G (π ∘ e) (rule ∘ e) i (x ∘ e) ≠ (x ∘ e) i := by
        rw [updateAgent_imitator_ne_iff G _ _ hr']
        exact (imitatorPrefers_iso e π i x (x (e i)).other).mpr hp
      rw [Strategy.ne_iff_eq_other.mp hsw, Strategy.ne_iff_eq_other.mp hsw']
      rfl

theorem trajectory_iso {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (π : W → Matrix Strategy Strategy ℝ)
    (rule : W → UpdateRule) (a : ℕ → W) (x₀ : W → Strategy) (t : ℕ) :
    trajectory G (π ∘ e) (rule ∘ e) (e.symm ∘ a) (x₀ ∘ e) t =
      trajectory H π rule a x₀ t ∘ e := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext j
    rw [trajectory_succ, ih]
    simp only [Function.comp_apply, trajectory_succ]
    by_cases hj : j = e.symm (a t)
    · subst hj
      simp [updateAgent_iso e]
    · have hej : e j ≠ a t := fun h ↦ hj (by rw [← h, e.symm_apply_apply])
      simp [hj, hej]

theorem equilibrates_of_iso {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) {π : W → Matrix Strategy Strategy ℝ}
    {rule : W → UpdateRule} (hG : Equilibrates G (π ∘ e) (rule ∘ e)) :
    Equilibrates H π rule := by
  rw [equilibrates_def] at hG ⊢
  intro x₀ a ha
  have ha' : IsPersistent (e.symm ∘ a) := by
    rw [isPersistent_iff] at ha ⊢
    intro v t
    obtain ⟨t', ht', hat'⟩ := ha (e v) t
    exact ⟨t', ht', by simp [hat']⟩
  obtain ⟨T, hT⟩ := hG (x₀ ∘ e) (e.symm ∘ a) ha'
  refine ⟨T, ?_⟩
  rw [isEquilibrium_iff_forall_updateAgent_eq] at hT ⊢
  intro w
  have hw := hT (e.symm w)
  rw [trajectory_iso e, updateAgent_iso e] at hw
  simpa using hw

/-! ### Appendix Lemma `lem_impossible` (`main.tex:678-686`) -/

/-- State-level impossibility lemma (generalized to $\deg(p_{-1}) \le 2$ and arbitrary strategy
$s$): if $p$ has degree $2$ with distinct neighbors $p_{-1}$ and $p_{+1}$, $\deg(p_{-1}) \le 2$,
and $p$ tends to switch from $s$ to $s.\mathrm{other}$ at state $x$ where
$(x_{p_{-1}}, x_p, x_{p_{+1}}) = (s, s, s.\mathrm{other})$, then $p$ does not tend to switch at
any state $y$ where $(y_{p_{-1}}, y_p, y_{p_{+1}}) = (s, s.\mathrm{other}, s.\mathrm{other})$ and
$u_{p_{+1}}(y) \ge u_{p_{+1}}(x)$. -/
theorem not_tendToSwitch_of_tendToSwitch_deg_le_two {V : Type*} [Fintype V] (G : SimpleGraph V)
    {π : V → Matrix Strategy Strategy ℝ} {rule : V → UpdateRule}
    (hπ : ∀ i, IsCoordinatingPayoff (π i))
    {pPrev p pNext : V}
    (hdegPrev : (G.neighborSet pPrev).ncard ≤ 2)
    (hdegP : (G.neighborSet p).ncard = 2)
    (hadj1 : G.Adj pPrev p) (hadj2 : G.Adj p pNext) (hne : pPrev ≠ pNext)
    {x y : V → Strategy} {s : Strategy}
    (hxPrev : x pPrev = s) (hxP : x p = s) (hxNext : x pNext = s.other)
    (hyPrev : y pPrev = s) (hyP : y p = s.other) (hyNext : y pNext = s.other)
    (huNext : utility G π pNext x ≤ utility G π pNext y)
    (hswX : updateAgent G π rule p x ≠ x p) :
    updateAgent G π rule p y = y p := by
  classical
  have hNp : G.neighborFinset p = {pPrev, pNext} := by
    have hsub : ({pPrev, pNext} : Finset V) ⊆ G.neighborFinset p := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact (G.mem_neighborFinset p _).mpr hadj1.symm
      · exact (G.mem_neighborFinset p _).mpr hadj2
    have hcard_pair : ({pPrev, pNext} : Finset V).card = 2 := Finset.card_pair hne
    have hcard_N : (G.neighborFinset p).card = 2 := by
      rw [← Set.ncard_coe_finset]
      simpa [SimpleGraph.coe_neighborFinset] using hdegP
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  by_contra hswY
  have hswY' : updateAgent G π rule p y ≠ y p := hswY
  cases hr : rule p with
  | bestResponder =>
    have hcntX : neighborStrategyCount G x p s = 1 := by
      rw [neighborStrategyCount_eq_card_filter, hNp]
      have hfilt : ({pPrev, pNext} : Finset V).filter (fun j ↦ x j = s) = {pPrev} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hj⟩
          · rfl
          · exact absurd (hxNext.symm.trans hj) (Strategy.other_ne s)
        · rintro rfl
          exact ⟨Or.inl rfl, hxPrev⟩
      rw [hfilt, Finset.card_singleton]
    have hcntY : neighborStrategyCount G y p s = 1 := by
      rw [neighborStrategyCount_eq_card_filter, hNp]
      have hfilt : ({pPrev, pNext} : Finset V).filter (fun j ↦ y j = s) = {pPrev} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hj⟩
          · rfl
          · exact absurd (hyNext.symm.trans hj) (Strategy.other_ne s)
        · rintro rfl
          exact ⟨Or.inl rfl, hyPrev⟩
      rw [hfilt, Finset.card_singleton]
    have hlt := not_bestResponder_opposite_switch G (hπ p) hr hxP hyP hswX hswY'
    omega
  | imitator =>
    rw [updateAgent_imitator_ne_iff G π rule hr, hxP, imitatorPrefers_iff] at hswX
    rw [updateAgent_imitator_ne_iff G π rule hr, hyP, Strategy.other_other,
      imitatorPrefers_iff] at hswY'
    obtain ⟨jX, hjX_adj, hjX_s, hgtX⟩ := hswX
    obtain ⟨jY, hjY_adj, hjY_s, hgtY⟩ := hswY'
    have hjX_eq : jX = pNext := by
      have hm : jX ∈ ({pPrev, pNext} : Finset V) :=
        hNp ▸ (G.mem_neighborFinset p jX).mpr hjX_adj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl
      · exact absurd (hxPrev.symm.trans hjX_s) (Strategy.ne_other s)
      · rfl
    have hjY_eq : jY = pPrev := by
      have hm : jY ∈ ({pPrev, pNext} : Finset V) :=
        hNp ▸ (G.mem_neighborFinset p jY).mpr hjY_adj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl
      · rfl
      · exact absurd (hyNext.symm.trans hjY_s) (Strategy.other_ne s)
    rw [hjX_eq] at hgtX
    rw [hjY_eq] at hgtY
    have h1 : utility G π pPrev x < utility G π pNext x :=
      hgtX pPrev hadj1.symm (by rw [Strategy.other_other, hxPrev])
    have h2 : utility G π pNext y < utility G π pPrev y :=
      hgtY pNext hadj2 hyNext
    have hprev : utility G π pPrev y ≤ utility G π pPrev x :=
      utility_le_of_deg_le_two G (hπ pPrev) hdegPrev hadj1 hyPrev hxPrev hyP hxP
    linarith

/-- Appendix Lemma `lem_impossible` (`main.tex:678-686`): if neighboring agents $p_{-1}$ and $p$
each have degree $2$ (with $p_{+1}$ the other neighbor of $p$), $p$ tends to switch at time $T$
with $(x_{p_{-1}}, x_p, x_{p_{+1}})(T) = (\mathtt{A}, \mathtt{A}, \mathtt{B})$, then $p$ does
not tend to switch at any time $T'$ where
$(x_{p_{-1}}, x_p, x_{p_{+1}})(T') = (\mathtt{A}, \mathtt{B}, \mathtt{B})$ and
$u_{p_{+1}}(T') \ge u_{p_{+1}}(T)$. -/
theorem lem_impossible {V : Type*} [Fintype V] (G : SimpleGraph V)
    {π : V → Matrix Strategy Strategy ℝ} {rule : V → UpdateRule}
    (hπ : ∀ i, IsCoordinatingPayoff (π i))
    (a : ℕ → V) (x₀ : V → Strategy)
    {pPrev p pNext : V}
    (hdegPrev : (G.neighborSet pPrev).ncard = 2)
    (hdegP : (G.neighborSet p).ncard = 2)
    (hadj1 : G.Adj pPrev p) (hadj2 : G.Adj p pNext) (hne : pPrev ≠ pNext)
    {T T' : ℕ}
    (hxT : trajectory G π rule a x₀ T pPrev = .A ∧
      trajectory G π rule a x₀ T p = .A ∧
      trajectory G π rule a x₀ T pNext = .B)
    (hxT' : trajectory G π rule a x₀ T' pPrev = .A ∧
      trajectory G π rule a x₀ T' p = .B ∧
      trajectory G π rule a x₀ T' pNext = .B)
    (hu : utility G π pNext (trajectory G π rule a x₀ T) ≤
      utility G π pNext (trajectory G π rule a x₀ T'))
    (hswT : updateAgent G π rule p (trajectory G π rule a x₀ T) ≠
      trajectory G π rule a x₀ T p) :
    updateAgent G π rule p (trajectory G π rule a x₀ T') =
      trajectory G π rule a x₀ T' p :=
  not_tendToSwitch_of_tendToSwitch_deg_le_two G hπ hdegPrev.le hdegP hadj1 hadj2 hne
    hxT.1 hxT.2.1 hxT.2.2 hxT'.1 hxT'.2.1 hxT'.2.2 hu hswT

/-! ### Lemma `lem_periodic_activation_seq` (`main.tex:462-464`) -/

/-- Strengthened periodicity extraction: if a persistent activation sequence $a$ fails to
equilibrate from $x_0$, then for any threshold $t_{\mathrm{start}}$ there exist $T > 0$,
$t_0 \ge t_{\mathrm{start}}$, and a persistent activation sequence $b$ agreeing with $a$ on
$[0, t_0 + T)$ that is periodic of period $T$ after $t_0$ and does not equilibrate. -/
theorem exists_persistent_eventuallyPeriodic_after {V : Type*} [Fintype V] (G : SimpleGraph V)
    (π : V → Matrix Strategy Strategy ℝ) (rule : V → UpdateRule)
    {x₀ : V → Strategy} {a : ℕ → V} (ha : IsPersistent a)
    (hneq : ∀ t : ℕ, ¬ IsEquilibrium G π rule (trajectory G π rule a x₀ t))
    (tStart : ℕ) :
    ∃ (b : ℕ → V) (T : ℕ) (t₀ : ℕ),
      0 < T ∧ tStart ≤ t₀ ∧
      (∀ t < t₀ + T, b t = a t) ∧
      IsPersistent b ∧
      (∀ t : ℕ, b (t₀ + t + T) = b (t₀ + t) ∧
        trajectory G π rule b x₀ (t₀ + t + T) = trajectory G π rule b x₀ (t₀ + t)) ∧
      (∀ t : ℕ, ¬ IsEquilibrium G π rule (trajectory G π rule b x₀ t)) := by
  classical
  rw [isPersistent_iff] at ha
  obtain ⟨xStar, hxStar_inf⟩ := Finite.exists_infinite_fiber (trajectory G π rule a x₀)
  have hxStar : {t : ℕ | trajectory G π rule a x₀ t = xStar}.Infinite :=
    Set.infinite_coe_iff.mp hxStar_inf
  obtain ⟨t₀, ht₀_eq, ht₀_ge⟩ := (Set.infinite_iff_exists_gt.mp hxStar) tStart
  have hcov_all : ∃ M : ℕ, t₀ < M ∧ ∀ v : V, ∃ t, t₀ ≤ t ∧ t < M ∧ a t = v := by
    have hpick : ∀ v : V, ∃ t ≥ t₀, a t = v := fun v ↦ ha v t₀
    choose f hf_ge hf_eq using hpick
    refine ⟨Finset.univ.sup f + t₀ + 1, by omega, fun v ↦ ?_⟩
    refine ⟨f v, hf_ge v, ?_, hf_eq v⟩
    have hle : f v ≤ Finset.univ.sup f := Finset.le_sup (Finset.mem_univ v)
    omega
  obtain ⟨M, hM_gt, hM_cov⟩ := hcov_all
  obtain ⟨t₁, ht₁_eq, ht₁_gt⟩ := (Set.infinite_iff_exists_gt.mp hxStar) M
  let T : ℕ := t₁ - t₀
  have hT_pos : 0 < T := by omega
  have ht₁_add : t₀ + T = t₁ := by omega
  let b : ℕ → V := fun t ↦ if t < t₀ then a t else a (t₀ + (t - t₀) % T)
  have hb_prefix : ∀ t < t₀ + T, b t = a t := by
    intro t ht
    dsimp only [b]
    split_ifs with hlt
    · rfl
    · have hsub : t - t₀ < T := by omega
      rw [Nat.mod_eq_of_lt hsub]
      congr 1
      omega
  have hb_per : ∀ t : ℕ, b (t₀ + t + T) = b (t₀ + t) := by
    intro t
    dsimp only [b]
    have h1 : ¬ t₀ + t + T < t₀ := by omega
    have h2 : ¬ t₀ + t < t₀ := by omega
    simp only [h1, h2, ↓reduceIte]
    have hmod : (t₀ + t + T - t₀) % T = (t₀ + t - t₀) % T := by
      have hsub1 : t₀ + t + T - t₀ = (t₀ + t - t₀) + T := by omega
      rw [hsub1, Nat.add_mod_right]
    rw [hmod]
  have htraj_le : ∀ t ≤ t₀ + T, trajectory G π rule b x₀ t = trajectory G π rule a x₀ t := by
    intro t ht
    exact trajectory_congr_prefix G π rule x₀ (fun k hk ↦ hb_prefix k (by omega))
  have htraj_base : trajectory G π rule b x₀ (t₀ + T) = trajectory G π rule b x₀ t₀ := by
    rw [htraj_le (t₀ + T) le_rfl, htraj_le t₀ (by omega), ht₁_add]
    exact ht₁_eq.trans ht₀_eq.symm
  have htraj_per : ∀ t : ℕ,
      trajectory G π rule b x₀ (t₀ + t + T) = trajectory G π rule b x₀ (t₀ + t) := by
    intro t
    induction t with
    | zero => simpa using htraj_base
    | succ t ih =>
      have h1 : t₀ + (t + 1) + T = (t₀ + t + T) + 1 := by omega
      have h2 : t₀ + (t + 1) = (t₀ + t) + 1 := by omega
      rw [h1, h2, trajectory_succ, trajectory_succ, hb_per t, ih]
  have htraj_mod : ∀ k : ℕ,
      trajectory G π rule b x₀ (t₀ + k) = trajectory G π rule b x₀ (t₀ + k % T) := by
    intro k
    have hdiv : k = k % T + T * (k / T) := (Nat.mod_add_div k T).symm
    conv_lhs => rw [hdiv]
    generalize k / T = q
    induction q with
    | zero => simp
    | succ q ih =>
      have hstep : t₀ + (k % T + T * (q + 1)) = t₀ + (k % T + T * q) + T := by ring
      rw [hstep, htraj_per, ih]
  have hb_pers : IsPersistent b := by
    rw [isPersistent_iff]
    intro v t
    obtain ⟨s, hs_ge, hs_lt, has⟩ := hM_cov v
    let r := s - t₀
    have hr_lt : r < T := by omega
    let q := t + 1
    refine ⟨t₀ + q * T + r, ?_, ?_⟩
    · have : q ≤ q * T := Nat.le_mul_of_pos_right q hT_pos
      omega
    · dsimp only [b]
      have hge : ¬ t₀ + q * T + r < t₀ := by omega
      simp only [hge, ↓reduceIte]
      have hsub : t₀ + q * T + r - t₀ = r + T * q := by
        rw [Nat.mul_comm T q]
        omega
      rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr_lt]
      have hadd : t₀ + r = s := by omega
      rw [hadd]
      exact has
  have hb_neq : ∀ t : ℕ, ¬ IsEquilibrium G π rule (trajectory G π rule b x₀ t) := by
    intro t
    by_cases ht : t < t₀
    · rw [htraj_le t (by omega)]
      exact hneq t
    · push Not at ht
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
      rw [htraj_mod k, htraj_le (t₀ + k % T) (by have := Nat.mod_lt k hT_pos; omega)]
      exact hneq (t₀ + k % T)
  exact ⟨b, T, t₀, hT_pos, by omega, hb_prefix, hb_pers, fun t ↦ ⟨hb_per t, htraj_per t⟩, hb_neq⟩

/-- Lemma `lem_periodic_activation_seq` (`main.tex:462-464`): if the coordinating imitation and
best-response dynamics do not equilibrate under some persistent activation sequence, then there
exists a persistent eventually periodic activation sequence under which the dynamics do not
equilibrate. -/
theorem lem_periodic_activation_seq {V : Type*} [Fintype V] (G : SimpleGraph V)
    (π : V → Matrix Strategy Strategy ℝ) (rule : V → UpdateRule)
    {x₀ : V → Strategy} {a : ℕ → V} (ha : IsPersistent a)
    (hneq : ∀ t : ℕ, ¬ IsEquilibrium G π rule (trajectory G π rule a x₀ t)) :
    ∃ b : ℕ → V, IsPersistent b ∧ IsEventuallyPeriodic G π rule b x₀ ∧
      ∀ t : ℕ, ¬ IsEquilibrium G π rule (trajectory G π rule b x₀ t) := by
  obtain ⟨b, T, t₀, hT, _, _, hb_pers, hb_per, hb_neq⟩ :=
    exists_persistent_eventuallyPeriodic_after G π rule ha hneq 0
  refine ⟨b, hb_pers, ?_, hb_neq⟩
  rw [isEventuallyPeriodic_def]
  exact ⟨T, hT, t₀, hb_per⟩

end Papers.arxiv_2306_03243
