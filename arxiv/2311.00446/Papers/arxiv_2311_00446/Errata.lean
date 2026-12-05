module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Wilkinson, "Weyl Group Representation
   of Billiard Trajectories for One-dimensional Hard Sphere Dynamics", arXiv:2311.00446 (v1),
   https://arxiv.org/abs/2311.00446. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2311_00446.LiouvilleInvariance

/-!
# Formal Counterexamples to Source Discrepancies (`arXiv:2311.00446v1`)

This module proves concrete, self-contained counterexamples on the canonical Euclidean and Weyl
group carriers of `Papers.arxiv_2311_00446` establishing each mathematical discrepancy documented
in `README.md#formalization-notes`.

## Main declarations

* `erratum_shift_scale_not_in_table`: for $N = 2$, $r = 1$, and $X = (0, 0) \in \mathcal{Q}$,
  $S_r(X) = (1, 2) \notin \mathcal{P}_r$ whereas $S_{2r}(X) = (2, 4) \in \mathcal{P}_r$
  (Section 1.1 Eqs. (4), (7); Section 2.1 Eqs. (12), (13); Section 3 Corollary 3.2 Eq. (50)).
* `erratum_shift_perm_composition_order`: for $N = 2$, $r = 1$, $\pi = (0\;1)$, and
  $X = (0, 2) \in \mathcal{Q}$, $(S_{2r} \circ \pi)(X) = (4, 4) \notin \mathcal{P}_1$, refuting
  $\mathcal{P}_r = \bigcup_{\pi \in \mathfrak{s}(N)} (S_{2r} \circ \pi)(\mathcal{Q})$
  (Section 2.1 Eq. (13); Section 1.1 Eq. (7)).
* `erratum_literalGoodInitialData_escapes_table`,
  `erratum_literalGoodInitialData_persistent_contact`,
  `erratum_literalGoodInitialData_multiPair_orbit`: three explicit points in the literal
  Definition 2.1 set $\mathcal{G}_{\mathrm{lit}}$ (Eqs. (22)--(23)) that fail
  $V \in T_X\mathcal{Q}$ ($N = 2$), fail non-persistent contact ($N = 2$), and undergo a
  simultaneous double-binary collision in
  $\sigma_{0,3}^{-1}\partial_{(\{0,1\},\{2,3\})}\mathcal{Q}$ ($N = 4$).
* `erratum_nonunique_without_locality`: for $N = 3$ and
  $Z_0 = ((0, 6, 100), (5, -1, -4)) \in \mathcal{G}$, without contact locality (`IsLocalCollision`),
  there exist two distinct momentum- and energy-conserving billiard trajectories on $\mathcal{Q}$
  with the same initial position and velocity (Section 2.4 Proposition 2.3 `\label{uniqueness}`
  and Section 4 Theorem 1.2 `\label{liouv}`).
* `erratum_flow_arbitrary_finite_exception`: for $N = 2$, allowing an arbitrary finite exceptional
  time set (not restricted to $\mathcal{T}(X)$) permits a flow agreeing with a local momentum- and
  energy-conserving billiard trajectory off a finite set that collapses $T\mathcal{Q}$ to $(0, 0)$
  at $t = 1$ and fails Liouville invariance (Section 2.4.2; Section 4 Theorem 1.2 `\label{liouv}`).
* `erratum_section3_cor_raw_sum_at_collision`: for $N = 2$ and $r = 1$, at $t = 1/2 \in
  \mathcal{T}(Z_0)$ the raw Weyl sum in Section 3 Corollary 3.2 (Eq. (50)) evaluates to
  $(0, 0) \notin \mathcal{P}_r$.
* `erratum_section4_chamber_image_mismatch`: for $N = 2$, $V = (-1, 0)$, and $t = 1$, the
  complement of $\bigcup_{h \in W} h(c + t V)$ contains the open ball $B(0, 1/2)$ and therefore
  has positive Lebesgue measure, refuting the null-complement claim in the proof of Theorem 4.1
  (Section 4, Eqs. (57)--(58)).
-/

namespace Papers.arxiv_2311_00446

open scoped Topology
open MeasureTheory

public section

/-- Explicit 2-particle configuration vector $(a, b) \in \mathbb{R}^2$. -/
@[expose] noncomputable def vec2 (a b : ℝ) : ConfigSpace 2 :=
  WithLp.toLp 2 ![a, b]

@[simp]
theorem vec2_zero (a b : ℝ) : vec2 a b 0 = a := rfl

@[simp]
theorem vec2_one (a b : ℝ) : vec2 a b 1 = b := rfl

/-- Explicit 3-particle configuration vector $(a, b, c) \in \mathbb{R}^3$. -/
@[expose] noncomputable def vec3 (a b c : ℝ) : ConfigSpace 3 :=
  WithLp.toLp 2 ![a, b, c]

@[simp]
theorem vec3_zero (a b c : ℝ) : vec3 a b c 0 = a := rfl

@[simp]
theorem vec3_one (a b c : ℝ) : vec3 a b c 1 = b := rfl

@[simp]
theorem vec3_two (a b c : ℝ) : vec3 a b c 2 = c := rfl

/-- Explicit 4-particle configuration vector $(a, b, c, d) \in \mathbb{R}^4$. -/
@[expose] noncomputable def vec4 (a b c d : ℝ) : ConfigSpace 4 :=
  WithLp.toLp 2 ![a, b, c, d]

@[simp]
theorem vec4_zero (a b c d : ℝ) : vec4 a b c d 0 = a := rfl

@[simp]
theorem vec4_one (a b c d : ℝ) : vec4 a b c d 1 = b := rfl

@[simp]
theorem vec4_two (a b c d : ℝ) : vec4 a b c d 2 = c := rfl

@[simp]
theorem vec4_three (a b c d : ℝ) : vec4 a b c d 3 = d := rfl

/-- For $N = 2$, $r = 1$, and $X = (0, 0) \in \mathcal{Q}$, the unscaled shift $S_r(X) = (1, 2)$
does not belong to $\mathcal{P}_r$ (since $|1 - 2| = 1 < 2r$), whereas
$S_{2r}(X) = (2, 4) \in \mathcal{P}_r$. -/
theorem erratum_shift_scale_not_in_table :
    vec2 0 0 ∈ fundamentalTable 2 ∧
      shiftMap 2 1 (vec2 0 0) ∉ hardSphereTable 2 1 ∧
      shiftMap 2 (2 * 1) (vec2 0 0) ∈ hardSphereTable 2 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_fundamentalTable_iff]
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  · rw [mem_hardSphereTable_iff]
    push Not
    refine ⟨0, 1, by decide, ?_⟩
    simp only [shiftMap_apply, vec2_zero, vec2_one]
    norm_num
  · rw [mem_hardSphereTable_iff]
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [shiftMap_apply] at hij ⊢ <;> norm_num

/-- For $N = 2$, $r = 1$, $\pi = (0\;1)$, and $X = (0, 2) \in \mathcal{Q}$,
$(S_{2r} \circ \pi)(X) = (4, 4) \notin \mathcal{P}_1$, showing that
$\bigcup_{\pi \in \mathfrak{s}(2)} (S_{2r} \circ \pi)(\mathcal{Q}) \neq \mathcal{P}_1$. -/
theorem erratum_shift_perm_composition_order :
    let π : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    vec2 0 2 ∈ fundamentalTable 2 ∧
      shiftMap 2 (2 * 1) (permAction π (vec2 0 2)) ∉ hardSphereTable 2 1 ∧
      (⋃ σ : Equiv.Perm (Fin 2),
        (fun Y => shiftMap 2 (2 * 1) (permAction σ Y)) '' fundamentalTable 2) ≠
          hardSphereTable 2 1 := by
  intro π
  have hQ : vec2 0 2 ∈ fundamentalTable 2 := by
    rw [mem_fundamentalTable_iff]
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have hnotP : shiftMap 2 (2 * 1) (permAction π (vec2 0 2)) ∉ hardSphereTable 2 1 := by
    rw [mem_hardSphereTable_iff]
    push Not
    refine ⟨0, 1, by decide, ?_⟩
    simp [π, shiftMap_apply, permAction_apply]
    norm_num
  refine ⟨hQ, hnotP, fun hEq => hnotP ?_⟩
  rw [← hEq, Set.mem_iUnion]
  exact ⟨π, vec2 0 2, hQ, rfl⟩

/-- For $N = 2$, $X_0 = (0, 0) \in \partial\mathcal{Q}$, and $V_0 = (0, 1)$, $(X_0, V_0)$ belongs
to the literal good-initial-data set $\mathcal{G}_{\mathrm{lit}}$ (because
$\Gamma \setminus \Gamma_2 = \varnothing$ for $N = 2$), yet $V_0 \notin T_{X_0}\mathcal{Q}$ and
$X_0 + (-1) V_0 = (0, -1) \notin \mathcal{Q}$. -/
theorem erratum_literalGoodInitialData_escapes_table :
    let Z₀ : ConfigSpace 2 × ConfigSpace 2 := (vec2 0 0, vec2 0 1)
    Z₀ ∈ literalGoodInitialData 2 ∧
      Z₀ ∉ tableTangentBundle 2 ∧
      Z₀.1 + (-1 : ℝ) • Z₀.2 ∉ fundamentalTable 2 := by
  intro Z₀
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_literalGoodInitialData_iff, mem_literalGoodFiber_iff]
    refine ⟨?_, ?_⟩
    · rw [mem_fundamentalTable_iff]
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [Z₀] at hij ⊢
    · intro s hmem
      rcases Set.mem_iUnion.mp hmem with ⟨γ, hmem1⟩
      rcases Set.mem_iUnion.mp hmem1 with ⟨⟨hchain, hnotbin⟩, _⟩
      rcases (isChain_def 2 γ).mp hchain with ⟨⟨L, hL⟩, hlinks, _⟩
      have hge2 : 2 ≤ (γ.biUnion id).card :=
        (hlinks L hL).two_le_card.trans (Finset.card_le_card (Finset.subset_biUnion_of_mem id hL))
      have hle2 : (γ.biUnion id).card ≤ 2 := by
        simpa using Finset.card_le_card (Finset.subset_univ (γ.biUnion id))
      exact hnotbin ((isBinaryChain_def 2 γ).mpr ⟨hchain, by omega⟩)
  · intro hT
    have hV := (mem_tableTangentBundle_iff.mp hT).2
    rw [mem_tangentFiber_iff] at hV
    have hdiff := hV.2 0 (by decide : 0 + 1 < 2) (by simp [Z₀])
    simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.zero_add, Fin.mk_one,
      vec2_zero, vec2_one, Z₀] at hdiff
    linarith
  · rw [mem_fundamentalTable_iff]
    intro hmon
    have hle := hmon (by decide : (0 : Fin 2) ≤ 1)
    simp [Z₀] at hle
    linarith

/-- For $N = 2$, $X_0 = (0, 0) \in \partial\mathcal{Q}$, and $V_0 = (1, 1) \in T_{X_0}\mathcal{Q}$,
$(X_0, V_0) \in \mathcal{G}_{\mathrm{lit}} \cap T\mathcal{Q}$, yet
$X_0 + s V_0 = (s, s) \in \partial\mathcal{Q}$ for every $s \in \mathbb{R}$, so
$\mathcal{D}(Z_0) = \mathbb{R}$ is infinite. -/
theorem erratum_literalGoodInitialData_persistent_contact :
    let Z₀ : ConfigSpace 2 × ConfigSpace 2 := (vec2 0 0, vec2 1 1)
    Z₀ ∈ literalGoodInitialData 2 ∧
      Z₀ ∈ tableTangentBundle 2 ∧
      ∀ s : ℝ, s ∈ discontinuitySet 2 Z₀ := by
  intro Z₀
  have hX0 : Z₀.1 ∈ fundamentalTable 2 := by
    rw [mem_fundamentalTable_iff]
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [Z₀] at hij ⊢
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_literalGoodInitialData_iff, mem_literalGoodFiber_iff]
    refine ⟨hX0, fun s hmem => ?_⟩
    rcases Set.mem_iUnion.mp hmem with ⟨γ, hmem1⟩
    rcases Set.mem_iUnion.mp hmem1 with ⟨⟨hchain, hnotbin⟩, _⟩
    rcases (isChain_def 2 γ).mp hchain with ⟨⟨L, hL⟩, hlinks, _⟩
    have hge2 : 2 ≤ (γ.biUnion id).card :=
      (hlinks L hL).two_le_card.trans (Finset.card_le_card (Finset.subset_biUnion_of_mem id hL))
    have hle2 : (γ.biUnion id).card ≤ 2 := by
      simpa using Finset.card_le_card (Finset.subset_univ (γ.biUnion id))
    exact hnotbin ((isBinaryChain_def 2 γ).mpr ⟨hchain, by omega⟩)
  · rw [mem_tableTangentBundle_iff, mem_tangentFiber_iff]
    refine ⟨hX0, hX0, fun i hi _ => ?_⟩
    fin_cases i
    · simp [Z₀]
    · simp at hi
  · intro s
    rw [discontinuitySet_def, Set.mem_ofPred_eq, mem_hyperplanePencil_iff]
    refine ⟨0, 1, by decide, ?_⟩
    simp [Z₀]

/-- For $N = 4$, the initial datum $X_0 = (0, 1, 2, 4) \in \mathcal{Q}^\circ$ and
$V_0 = (10/3, 1, 8/3, 0)$ satisfies
$X_0 + s V_0 \notin \bigcup_{\gamma \in \Gamma \setminus \Gamma_2} \partial_\gamma\mathcal{Q}$
for all $s \in \mathbb{R}$ (so $Z_0 \in \mathcal{G}_{\mathrm{lit}}$), yet at $s = 3$ we have
$X_0 + 3 V_0 = (10, 4, 10, 4) \in \sigma_{0,3}^{-1} \partial_{(\{0,1\},\{2,3\})}\mathcal{Q}$
(a simultaneous double-binary collision in $g^{-1}\partial_\gamma\mathcal{Q}$), so
$Z_0 \notin \mathcal{G}$. -/
theorem erratum_literalGoodInitialData_multiPair_orbit :
    let Z₀ : ConfigSpace 4 × ConfigSpace 4 :=
      (vec4 0 1 2 4, vec4 (10 / 3) 1 (8 / 3) 0)
    Z₀ ∈ literalGoodInitialData 4 ∧ Z₀ ∉ goodInitialData 4 := by
  intro Z₀
  refine ⟨?_, ?_⟩
  · rw [mem_literalGoodInitialData_iff, mem_literalGoodFiber_iff]
    refine ⟨?_, ?_⟩
    · rw [mem_fundamentalTable_iff]
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [Z₀] at hij ⊢
      norm_num
    · intro s hmem
      rcases Set.mem_iUnion.mp hmem with ⟨γ, hmem1⟩
      rcases Set.mem_iUnion.mp hmem1 with ⟨⟨hchain, hnotbin⟩, hbc⟩
      rcases mem_boundaryComponent_iff.mp hbc with ⟨hbd, hconst⟩
      rcases mem_tableBoundary_iff.mp hbd with ⟨hQ, _⟩
      have h01 : (Z₀.1 + s • Z₀.2) 0 ≤ (Z₀.1 + s • Z₀.2) 1 :=
        (mem_fundamentalTable_iff.mp hQ) (by decide : (0 : Fin 4) ≤ 1)
      have h12 : (Z₀.1 + s • Z₀.2) 1 ≤ (Z₀.1 + s • Z₀.2) 2 :=
        (mem_fundamentalTable_iff.mp hQ) (by decide : (1 : Fin 4) ≤ 2)
      have h23 : (Z₀.1 + s • Z₀.2) 2 ≤ (Z₀.1 + s • Z₀.2) 3 :=
        (mem_fundamentalTable_iff.mp hQ) (by decide : (2 : Fin 4) ≤ 3)
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec4_zero, vec4_one, vec4_two,
        vec4_three, Z₀] at h01 h12 h23
      have hne02 : (Z₀.1 + s • Z₀.2) 0 ≠ (Z₀.1 + s • Z₀.2) 2 := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec4_zero, vec4_two, Z₀]
        linarith
      have hne03 : (Z₀.1 + s • Z₀.2) 0 ≠ (Z₀.1 + s • Z₀.2) 3 := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec4_zero, vec4_three, Z₀]
        linarith
      have hne13 : (Z₀.1 + s • Z₀.2) 1 ≠ (Z₀.1 + s • Z₀.2) 3 := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec4_one, vec4_three, Z₀]
        linarith
      have hne23 : (Z₀.1 + s • Z₀.2) 2 ≠ (Z₀.1 + s • Z₀.2) 3 := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec4_two, vec4_three, Z₀]
        linarith
      have hno3 : (3 : Fin 4) ∉ γ.biUnion id := by
        intro h3
        rcases Finset.mem_biUnion.mp h3 with ⟨L, hL, h3L⟩
        rcases (isChain_def 4 γ).mp hchain with ⟨_, hlinks, _⟩
        have hc2 : 2 ≤ L.card := (hlinks L hL).two_le_card
        have hsub3 : L ⊆ ({3} : Finset (Fin 4)) := by
          intro y hy
          have hy3 := hconst L hL 3 h3L y hy
          fin_cases y
          · exact absurd hy3.symm hne03
          · exact absurd hy3.symm hne13
          · exact absurd hy3.symm hne23
          · simp
        have hle1 : L.card ≤ 1 := by simpa using Finset.card_le_card hsub3
        omega
      have hnot_pair : ∀ a b : Fin 4,
          (Z₀.1 + s • Z₀.2) a ≠ (Z₀.1 + s • Z₀.2) b →
          ¬ (a ∈ γ.biUnion id ∧ b ∈ γ.biUnion id) := by
        intro a b hab ⟨ha, hb⟩
        rcases Finset.mem_biUnion.mp ha with ⟨La, hLa, haLa⟩
        rcases Finset.mem_biUnion.mp hb with ⟨Lb, hLb, hbLb⟩
        by_cases hLab : La = Lb
        · subst hLab
          exact hab (hconst La hLa a haLa b hbLb)
        · rcases (isChain_def 4 γ).mp hchain with ⟨_, hlinks, hdisj⟩
          have hdisj_ab : Disjoint La Lb := hdisj hLa hLb hLab
          have hc_a : 2 ≤ La.card := (hlinks La hLa).two_le_card
          have hc_b : 2 ≤ Lb.card := (hlinks Lb hLb).two_le_card
          have hsub_u : La ∪ Lb ⊆ ({0, 1, 2} : Finset (Fin 4)) := by
            intro x hx
            have hx_u : x ∈ γ.biUnion id := by
              rw [Finset.mem_biUnion]
              rcases Finset.mem_union.mp hx with hxa | hxb
              · exact ⟨La, hLa, hxa⟩
              · exact ⟨Lb, hLb, hxb⟩
            fin_cases x
            · simp
            · simp
            · simp
            · exact absurd hx_u hno3
          have hcard_u : (La ∪ Lb).card = La.card + Lb.card :=
            Finset.card_union_of_disjoint hdisj_ab
          have hle3 : (La ∪ Lb).card ≤ 3 := by
            simpa using Finset.card_le_card hsub_u
          omega
      have hsub2 : γ.biUnion id ⊆ ({0, 1} : Finset (Fin 4)) ∨
          γ.biUnion id ⊆ ({1, 2} : Finset (Fin 4)) := by
        by_cases h0 : (0 : Fin 4) ∈ γ.biUnion id
        · left
          intro x hx
          fin_cases x
          · simp
          · simp
          · exact absurd ⟨h0, hx⟩ (hnot_pair 0 2 hne02)
          · exact absurd hx hno3
        · right
          intro x hx
          fin_cases x
          · exact absurd hx h0
          · simp
          · simp
          · exact absurd hx hno3
      rcases (isChain_def 4 γ).mp hchain with ⟨⟨L, hL⟩, hlinks, _⟩
      have hge2 : 2 ≤ (γ.biUnion id).card :=
        (hlinks L hL).two_le_card.trans (Finset.card_le_card (Finset.subset_biUnion_of_mem id hL))
      rcases hsub2 with hs1 | hs2
      · have hle : (γ.biUnion id).card ≤ 2 := by simpa using Finset.card_le_card hs1
        exact hnotbin ((isBinaryChain_def 4 γ).mpr ⟨hchain, by omega⟩)
      · have hle : (γ.biUnion id).card ≤ 2 := by simpa using Finset.card_le_card hs2
        exact hnotbin ((isBinaryChain_def 4 γ).mpr ⟨hchain, by omega⟩)
  · intro hG
    have hG' := mem_goodInitialData_iff.mp hG
    have h3 : Z₀.1 + (3 : ℝ) • Z₀.2 ∈ nonBinaryOrbit 4 := by
      rw [mem_nonBinaryOrbit_iff]
      refine ⟨0, 2, 1, 3, by decide, by decide, by decide, ?_, ?_⟩
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec4_zero, vec4_two, Z₀]
        norm_num
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec4_one, vec4_three, Z₀]
        norm_num
    exact hG'.2.2 3 h3

/-- Without contact locality (`IsLocalCollision`), for $N = 3$ and
$Z_0 = ((0, 6, 100), (5, -1, -4)) \in \mathcal{G}$, there exist two distinct momentum- and
energy-conserving billiard trajectories $X_1, X_2 : \mathbb{R} \to \mathcal{Q}$ starting at $Z_0$
($X_1$ is the Weyl trajectory with post-collision velocity $(-1, 5, -4)$ on $(1, 94/9)$, while
$X_2$ jumps to velocity $(-4, -1, 5)$ at $t = 1$ even though particle $2$ is at
$x_2(1) = 96 > 5$). -/
theorem erratum_nonunique_without_locality :
    let Z₀ : ConfigSpace 3 × ConfigSpace 3 := (vec3 0 6 100, vec3 5 (-1) (-4))
    Z₀ ∈ goodInitialData 3 ∧
      ∃ X₁ X₂ : ℝ → ConfigSpace 3,
        IsBilliardTrajectory 3 X₁ ∧ ConservesMomentumAndEnergy X₁ ∧
          X₁ 0 = Z₀.1 ∧ velocityMap X₁ 0 = Z₀.2 ∧
        IsBilliardTrajectory 3 X₂ ∧ ConservesMomentumAndEnergy X₂ ∧
          X₂ 0 = Z₀.1 ∧ velocityMap X₂ 0 = Z₀.2 ∧
        X₁ ≠ X₂ := by
  intro Z₀
  have hG : Z₀ ∈ goodInitialData 3 := by
    rw [mem_goodInitialData_iff, mem_tableTangentBundle_iff, mem_tangentFiber_iff]
    have hQ0 : Z₀.1 ∈ fundamentalTable 3 := by
      rw [mem_fundamentalTable_iff]
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [Z₀] at hij ⊢
      norm_num
    refine ⟨⟨hQ0, hQ0, fun i hi heq => ?_⟩, ?_, ?_⟩
    · fin_cases i
      · dsimp only at heq
        simp only [Nat.zero_add, Fin.mk_one, vec3_one, Z₀] at heq
        norm_num at heq
      · dsimp only at heq
        have h12 : (⟨1 + 1, hi⟩ : Fin 3) = 2 := rfl
        simp only [h12, vec3_two, Z₀] at heq
        norm_num at heq
      · simp at hi
    · intro i j hij
      left
      fin_cases i <;> fin_cases j <;> simp [Z₀] at hij ⊢
    · intro s horb
      rcases mem_nonBinaryOrbit_iff.mp horb with ⟨i₁, j₁, i₂, j₂, hij1, hij2, hne, heq1, heq2⟩
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Z₀] at heq1 heq2
      fin_cases i₁ <;> fin_cases j₁ <;> simp at hij1 heq1 <;>
        fin_cases i₂ <;> fin_cases j₂ <;> simp at hij2 hne heq2 <;> linarith
  refine ⟨hG, ?_⟩
  let X₁ : ℝ → ConfigSpace 3 := weylTrajectory 3 Z₀
  let X₂ : ℝ → ConfigSpace 3 := fun t =>
    if t ≤ 1 then vec3 (5 * t) (6 - t) (100 - 4 * t)
    else vec3 (9 - 4 * t) (6 - t) (91 + 5 * t)
  have hX₁_bt := weylTrajectory_isBilliardTrajectory hG
  have hX₁_mom := weylTrajectory_conservesMomentumAndEnergy hG
  have hX₁_init := weylTrajectory_initial hG
  have hnotD_lt : ∀ s < (1 : ℝ), s ∉ discontinuitySet 3 Z₀ := by
    intro s hs hD
    rw [discontinuitySet_def, Set.mem_ofPred_eq] at hD
    rcases mem_hyperplanePencil_iff.mp hD with ⟨i, j, hij, heq⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Z₀] at heq
    fin_cases i <;> fin_cases j <;> simp at hij heq <;> linarith
  have hnotD_mid : ∀ s ∈ Set.Ioo (1 : ℝ) 10, s ∉ discontinuitySet 3 Z₀ := by
    intro s hs hD
    rcases hs with ⟨hs1, hs10⟩
    rw [discontinuitySet_def, Set.mem_ofPred_eq] at hD
    rcases mem_hyperplanePencil_iff.mp hD with ⟨i, j, hij, heq⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Z₀] at heq
    fin_cases i <;> fin_cases j <;> simp at hij heq <;> linarith
  have hX₁_lt : ∀ s < (1 : ℝ), X₁ s = Z₀.1 + s • Z₀.2 := by
    intro s hs
    rw [show X₁ s = weylTrajectory 3 Z₀ s from rfl,
      weylTrajectory_eq_raw_of_notMem (hnotD_lt s hs)]
    have hch : Z₀.1 + s • Z₀.2 ∈ (weylAction 3 1).symm '' fundamentalChamber 3 := by
      refine ⟨Z₀.1 + s • Z₀.2, ?_, by rw [← weylAction_inv_eq_symm, inv_one, weylAction_one]⟩
      rw [mem_fundamentalChamber_iff]
      intro i j hij
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Z₀]
      fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith
    rw [weylRawTrajectory_eq_of_mem_chamber hch, weylAction_one]
  let g01 : weylGroupA 3 := permMulEquivWeylGroupA 3 (Equiv.swap 0 1)
  have hX₁_mid : ∀ s ∈ Set.Ioo (1 : ℝ) 10, X₁ s = weylAction 3 g01 (Z₀.1 + s • Z₀.2) := by
    intro s hs
    have hs1 := hs.1
    have hs10 := hs.2
    rw [show X₁ s = weylTrajectory 3 Z₀ s from rfl,
      weylTrajectory_eq_raw_of_notMem (hnotD_mid s hs)]
    have hch : Z₀.1 + s • Z₀.2 ∈ (weylAction 3 g01).symm '' fundamentalChamber 3 := by
      refine ⟨weylAction 3 g01 (Z₀.1 + s • Z₀.2), ?_, by simp⟩
      rw [mem_fundamentalChamber_iff]
      intro i j hij
      simp only [g01, weylAction_perm, permAction_apply, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, Z₀]
      fin_cases i <;> fin_cases j <;> simp [Equiv.swap_apply_def] at hij ⊢ <;> linarith
    exact weylRawTrajectory_eq_of_mem_chamber hch
  have haffL : ∀ s : ℝ, vec3 (5 * s) (6 - s) (100 - 4 * s) =
      vec3 0 6 100 + s • vec3 5 (-1) (-4) := by
    intro s; ext i; fin_cases i <;> simp <;> ring
  have haffR : ∀ s : ℝ, vec3 (9 - 4 * s) (6 - s) (91 + 5 * s) =
      vec3 9 6 91 + s • vec3 (-4) (-1) 5 := by
    intro s; ext i; fin_cases i <;> simp <;> ring
  have hderivL : ∀ t : ℝ, HasDerivAt (fun s : ℝ => vec3 (5 * s) (6 - s) (100 - 4 * s))
      (vec3 5 (-1) (-4)) t := by
    intro t
    have hd : HasDerivAt (fun s : ℝ => vec3 0 6 100 + s • vec3 5 (-1) (-4))
        (vec3 5 (-1) (-4)) t := by
      simpa using ((hasDerivAt_id t).smul_const (vec3 5 (-1) (-4))).const_add (vec3 0 6 100)
    exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall haffL)
  have hderivR : ∀ t : ℝ, HasDerivAt (fun s : ℝ => vec3 (9 - 4 * s) (6 - s) (91 + 5 * s))
      (vec3 (-4) (-1) 5) t := by
    intro t
    have hd : HasDerivAt (fun s : ℝ => vec3 9 6 91 + s • vec3 (-4) (-1) 5)
        (vec3 (-4) (-1) 5) t := by
      simpa using ((hasDerivAt_id t).smul_const (vec3 (-4) (-1) 5)).const_add (vec3 9 6 91)
    exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall haffR)
  have hV₂ : ∀ t : ℝ, velocityMap X₂ t =
      if t ≤ 1 then vec3 5 (-1) (-4) else vec3 (-4) (-1) 5 := by
    intro t
    split_ifs with ht
    · have hhd : HasDerivWithinAt X₂ (vec3 5 (-1) (-4)) (Set.Iic t) t :=
        (hderivL t).hasDerivWithinAt.congr
          (fun s hs => by simp [X₂, le_trans (Set.mem_Iic.mp hs) ht]) (by simp [X₂, ht])
      exact velocityMap_eq_of_hasDerivWithinAt hhd
    · have hgt : (1 : ℝ) < t := not_le.mp ht
      have hev : X₂ =ᶠ[𝓝 t] fun s : ℝ => vec3 (9 - 4 * s) (6 - s) (91 + 5 * s) := by
        filter_upwards [eventually_gt_nhds hgt] with s hs
        simp [X₂, not_le.mpr hs]
      have hhd : HasDerivWithinAt X₂ (vec3 (-4) (-1) 5) (Set.Iic t) t :=
        ((hderivR t).congr_of_eventuallyEq hev).hasDerivWithinAt
      exact velocityMap_eq_of_hasDerivWithinAt hhd
  refine ⟨X₁, X₂, hX₁_bt, hX₁_mom, hX₁_init.1, hX₁_init.2, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isBilliardTrajectory_def]
    have hcontL : Continuous (fun s : ℝ => vec3 (5 * s) (6 - s) (100 - 4 * s)) := by
      rw [funext haffL]
      exact continuous_const.add (continuous_id.smul continuous_const)
    have hcontR : Continuous (fun s : ℝ => vec3 (9 - 4 * s) (6 - s) (91 + 5 * s)) := by
      rw [funext haffR]
      exact continuous_const.add (continuous_id.smul continuous_const)
    have hcont₂ : Continuous X₂ := by
      refine Continuous.if (fun a ha => ?_) hcontL hcontR
      change a ∈ frontier (Set.Iic (1 : ℝ)) at ha
      rw [frontier_Iic, Set.mem_singleton_iff] at ha
      subst ha
      ext i; fin_cases i <;> simp <;> norm_num
    refine ⟨(isPiecewiseAffine_def X₂).mpr ⟨hcont₂, {1}, fun t ht => ?_⟩,
      (isLeftRightDiff_def X₂).mpr fun t => ?_, fun t => ?_, fun τ hnd => ?_⟩
    · rw [Finset.mem_singleton] at ht
      rcases lt_or_gt_of_ne ht with hlt | hgt
      · refine ⟨(1 - t) / 2, by linarith, vec3 0 6 100, vec3 5 (-1) (-4), fun s hs => ?_⟩
        have hs1 : s ≤ 1 := by linarith [hs.2]
        simp [X₂, hs1, haffL s]
      · refine ⟨(t - 1) / 2, by linarith, vec3 9 6 91, vec3 (-4) (-1) 5, fun s hs => ?_⟩
        have hs1 : ¬ s ≤ 1 := by linarith [hs.1]
        simp [X₂, hs1, haffR s]
    · constructor
      · by_cases ht : t ≤ 1
        · exact ⟨vec3 5 (-1) (-4), (hderivL t).hasDerivWithinAt.congr
            (fun s hs => by simp [X₂, le_trans (Set.mem_Iic.mp hs) ht]) (by simp [X₂, ht])⟩
        · have hgt : (1 : ℝ) < t := not_le.mp ht
          have hev : X₂ =ᶠ[𝓝 t] fun s : ℝ => vec3 (9 - 4 * s) (6 - s) (91 + 5 * s) := by
            filter_upwards [eventually_gt_nhds hgt] with s hs
            simp [X₂, not_le.mpr hs]
          exact ⟨vec3 (-4) (-1) 5, ((hderivR t).congr_of_eventuallyEq hev).hasDerivWithinAt⟩
      · by_cases ht : (1 : ℝ) ≤ t
        · by_cases heq1 : t = 1
          · subst heq1
            exact ⟨vec3 (-4) (-1) 5, (hderivR 1).hasDerivWithinAt.congr
              (fun s hs => by
                rcases eq_or_lt_of_le (Set.mem_Ici.mp hs) with rfl | hgt
                · ext i; fin_cases i <;> simp [X₂] <;> norm_num
                · simp [X₂, not_le.mpr hgt])
              (by ext i; fin_cases i <;> simp [X₂] <;> norm_num)⟩
          · have hgt : (1 : ℝ) < t := lt_of_le_of_ne ht (Ne.symm heq1)
            have hev : X₂ =ᶠ[𝓝 t] fun s : ℝ => vec3 (9 - 4 * s) (6 - s) (91 + 5 * s) := by
              filter_upwards [eventually_gt_nhds hgt] with s hs
              simp [X₂, not_le.mpr hs]
            exact ⟨vec3 (-4) (-1) 5, ((hderivR t).congr_of_eventuallyEq hev).hasDerivWithinAt⟩
        · have hlt : t < 1 := not_le.mp ht
          have hev : X₂ =ᶠ[𝓝 t] fun s : ℝ => vec3 (5 * s) (6 - s) (100 - 4 * s) := by
            filter_upwards [eventually_lt_nhds hlt] with s hs
            simp [X₂, le_of_lt hs]
          exact ⟨vec3 5 (-1) (-4), ((hderivL t).congr_of_eventuallyEq hev).hasDerivWithinAt⟩
    · rw [mem_fundamentalTable_iff]
      intro i j hij
      dsimp only [X₂]
      split_ifs with ht
      · fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith
      · fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith
    · have hτ1 : τ = 1 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hev : X₂ =ᶠ[𝓝 τ] fun s : ℝ => vec3 (5 * s) (6 - s) (100 - 4 * s) := by
            filter_upwards [eventually_lt_nhds hlt] with s hs
            simp [X₂, le_of_lt hs]
          exact hnd ((hderivL τ).congr_of_eventuallyEq hev).differentiableAt
        · have hev : X₂ =ᶠ[𝓝 τ] fun s : ℝ => vec3 (9 - 4 * s) (6 - s) (91 + 5 * s) := by
            filter_upwards [eventually_gt_nhds hgt] with s hs
            simp [X₂, not_le.mpr hs]
          exact hnd ((hderivR τ).congr_of_eventuallyEq hev).differentiableAt
      subst hτ1
      rw [mem_tableBoundary_iff]
      refine ⟨?_, ?_⟩
      · rw [mem_fundamentalTable_iff]
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp [X₂] at hij ⊢ <;> norm_num
      · rw [interior_fundamentalTable, Set.mem_ofPred_eq]
        intro hstrict
        have hlt := hstrict (by decide : (0 : Fin 3) < 1)
        simp [X₂] at hlt
        norm_num at hlt
  · rw [conservesMomentumAndEnergy_def]
    intro t
    rw [hV₂ t, hV₂ 0]
    simp only [show (0 : ℝ) ≤ 1 by norm_num, ↓reduceIte]
    split_ifs <;> constructor
    · rfl
    · rfl
    · simp only [Fin.sum_univ_three, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        dotProduct, onesVec_apply, vec3_zero, vec3_one, vec3_two]
      norm_num
    · simp only [Fin.sum_univ_three, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs,
        vec3_zero, vec3_one, vec3_two]
      norm_num
  · simp only [X₂, show (0 : ℝ) ≤ 1 by norm_num, ↓reduceIte]
    ext i; fin_cases i <;> simp [Z₀]
  · simp only [hV₂ 0, show (0 : ℝ) ≤ 1 by norm_num, ↓reduceIte]
    rfl
  · intro hEq
    have h2 : X₁ 2 2 = X₂ 2 2 := congrArg (fun Z : ConfigSpace 3 => Z 2) (congrFun hEq 2)
    rw [hX₁_mid 2 ⟨by norm_num, by norm_num⟩] at h2
    have hsw : (Equiv.swap (0 : Fin 3) 1).symm 2 = 2 := by decide
    simp only [X₂, show ¬ ((2 : ℝ) ≤ 1) by norm_num, ↓reduceIte, g01, weylAction_perm,
      permAction_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Z₀] at h2
    rw [hsw, vec3_two, vec3_two, vec3_two] at h2
    norm_num at h2

/-- Allowing an arbitrary finite exceptional set (not restricted to the trajectory's collision
times) permits a one-parameter family $S^t : T\mathcal{Q} \to T\mathcal{Q}$ agreeing on every
$Z_0 \in T\mathcal{Q}$ with a local momentum- and energy-conserving billiard trajectory (matching
$Z_0$ on $\mathcal{G}$) outside a finite set, yet collapsing $T\mathcal{Q}$ to $(0, 0)$ at
$t = 1$ and failing Liouville invariance $S^1 \# \Lambda = \Lambda$. -/
theorem erratum_flow_arbitrary_finite_exception :
    let S : ℝ → ConfigSpace 2 × ConfigSpace 2 → ConfigSpace 2 × ConfigSpace 2 :=
      fun t Z => if t = 1 then (0, 0) else weylFlow 2 t Z
    (∀ t : ℝ, ∀ Z₀ ∈ tableTangentBundle 2, S t Z₀ ∈ tableTangentBundle 2) ∧
      (∀ Z₀ ∈ tableTangentBundle 2, ∃ X : ℝ → ConfigSpace 2,
        IsBilliardTrajectory 2 X ∧ ConservesMomentumAndEnergy X ∧ IsLocalCollision 2 X ∧
          (Z₀ ∈ goodInitialData 2 → X 0 = Z₀.1 ∧ velocityMap X 0 = Z₀.2) ∧
          ∃ F : Set ℝ, F.Finite ∧ ∀ t ∉ F, S t Z₀ = (X t, velocityMap X t)) ∧
      Measure.map (S 1) (liouvilleMeasure 2) ≠ liouvilleMeasure 2 := by
  intro S
  have hWFlow := (isBilliardFlow_def 2 (weylFlow 2)).mp (weylFlow_isBilliardFlow 2)
  have hzero_mem : ((0 : ConfigSpace 2), (0 : ConfigSpace 2)) ∈ tableTangentBundle 2 := by
    rw [mem_tableTangentBundle_iff, mem_tangentFiber_iff]
    refine ⟨mem_fundamentalTable_iff.mpr fun _ _ _ => le_rfl,
      mem_fundamentalTable_iff.mpr fun _ _ _ => le_rfl, fun _ _ _ => by simp⟩
  refine ⟨?_, ?_, ?_⟩
  · intro t Z₀ hZ₀
    dsimp only [S]
    split_ifs
    · exact hzero_mem
    · exact hWFlow.1 t Z₀ hZ₀
  · intro Z₀ hZ₀
    obtain ⟨X, hX, hmom, hloc, hinit, F, hFfin, _, hWF⟩ := hWFlow.2 Z₀ hZ₀
    refine ⟨X, hX, hmom, hloc, hinit, F ∪ {1}, hFfin.union (Set.finite_singleton 1),
      fun t ht => ?_⟩
    have ht1 : t ≠ 1 := fun h => ht (Or.inr h)
    have htF : t ∉ F := fun h => ht (Or.inl h)
    simp only [S, ht1, ↓reduceIte]
    exact hWF t htF
  · intro hMap
    let E : Set (ConfigSpace 2 × ConfigSpace 2) :=
      Metric.ball (vec2 0 2, vec2 0 0) (1 / 2)
    have hE_meas : MeasurableSet E := Metric.isOpen_ball.measurableSet
    have h0_not_E : ((0 : ConfigSpace 2), (0 : ConfigSpace 2)) ∉ E := by
      intro hmem
      rw [Metric.mem_ball, Prod.dist_eq] at hmem
      have hfst : dist (0 : ConfigSpace 2) (vec2 0 2) < 1 / 2 :=
        (le_max_left _ _).trans_lt hmem
      have hcoord : dist ((0 : ConfigSpace 2) 1) (vec2 0 2 1) ≤
          dist (0 : ConfigSpace 2) (vec2 0 2) := PiLp.dist_apply_le _ _ 1
      rw [dist_zero_left] at hfst
      simp only [PiLp.zero_apply, vec2_one, Real.dist_eq, zero_sub, abs_neg] at hcoord
      norm_num at hcoord
      linarith
    have hS1_eq : S 1 = fun _ => ((0 : ConfigSpace 2), (0 : ConfigSpace 2)) := by
      funext Z; simp [S]
    have hmap_zero : Measure.map (S 1) (liouvilleMeasure 2) E = 0 := by
      rw [hS1_eq, Measure.map_apply measurable_const hE_meas]
      have hpre : (fun _ : ConfigSpace 2 × ConfigSpace 2 =>
          ((0 : ConfigSpace 2), (0 : ConfigSpace 2))) ⁻¹' E = ∅ := by
        ext Z; simp [h0_not_E]
      rw [hpre, measure_empty]
    have hE_sub : E ⊆ tableTangentBundle 2 := by
      intro Z hZ
      rw [Metric.mem_ball, Prod.dist_eq] at hZ
      have hfst : dist Z.1 (vec2 0 2) < 1 / 2 := (le_max_left _ _).trans_lt hZ
      have h0 : |Z.1 0 - 0| < 1 / 2 := by
        have h := (PiLp.dist_apply_le Z.1 (vec2 0 2) 0).trans_lt hfst
        simpa [Real.dist_eq] using h
      have h1 : |Z.1 1 - 2| < 1 / 2 := by
        have h := (PiLp.dist_apply_le Z.1 (vec2 0 2) 1).trans_lt hfst
        simpa [Real.dist_eq] using h
      have hlt : Z.1 0 < Z.1 1 := by
        have h0' := (abs_lt.mp h0).2
        have h1' := (abs_lt.mp h1).1
        linarith
      have hint : Z.1 ∈ interior (fundamentalTable 2) := by
        rw [interior_fundamentalTable, Set.mem_ofPred_eq]
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp [hlt] at hij ⊢
      rw [mem_tableTangentBundle_iff]
      refine ⟨interior_subset hint, ?_⟩
      rw [tangentFiber_of_mem_interior hint]
      exact Set.mem_univ _
    have hpos : 0 < liouvilleMeasure 2 E := by
      rw [liouvilleMeasure_def, Measure.restrict_apply hE_meas, Set.inter_eq_left.mpr hE_sub]
      change 0 < (volume : Measure (ConfigSpace 2 × ConfigSpace 2)) E
      exact Metric.measure_ball_pos _ _ (by norm_num)
    have hEqE := congrArg (fun μ : Measure (ConfigSpace 2 × ConfigSpace 2) => μ E) hMap
    rw [hmap_zero] at hEqE
    exact ne_of_gt hpos hEqE.symm

/-- For $N = 2$, $r = 1$, and $W_0 = ((0, 1), (1, -1)) \in \mathcal{G}$, at the collision time
$t = 1/2 \in \mathcal{T}(Z_0)$ the unregularized Weyl sum vanishes to
$(0, 0) \notin \mathcal{P}_r$. -/
theorem erratum_section3_cor_raw_sum_at_collision :
    let W₀ : ConfigSpace 2 × ConfigSpace 2 := (vec2 0 1, vec2 1 (-1))
    let Z₀ : ConfigSpace 2 × ConfigSpace 2 := (shiftMap 2 (2 * 1) W₀.1, W₀.2)
    (∑ g : weylGroupA 2,
      Set.indicator (weylAction 2 g⁻¹ '' fundamentalChamber 2)
        (fun Y => shiftMap 2 (2 * 1) (weylAction 2 g Y))
        (shiftMap 2 (-(2 * 1)) Z₀.1 + (1 / 2 : ℝ) • Z₀.2)) = 0 ∧
      (0 : ConfigSpace 2) ∉ hardSphereTable 2 1 := by
  intro W₀ Z₀
  constructor
  · refine Finset.sum_eq_zero fun g _ => ?_
    refine Set.indicator_of_notMem (fun hmem => ?_) _
    have hpen : shiftMap 2 (-(2 * 1)) Z₀.1 + (1 / 2 : ℝ) • Z₀.2 ∈ hyperplanePencil 2 := by
      rw [mem_hyperplanePencil_iff]
      refine ⟨0, 1, by decide, ?_⟩
      simp only [Z₀, W₀, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, shiftMap_apply,
        vec2_zero, vec2_one]
      norm_num
    rcases hmem with ⟨Y, hYc, hEq⟩
    obtain ⟨σ, rfl⟩ := (permMulEquivWeylGroupA 2).surjective g
    have hsym : weylAction 2 (permMulEquivWeylGroupA 2 σ)⁻¹ Y = permAction σ.symm Y := by
      rw [← map_inv, weylAction_perm]
      rfl
    have hY_pen : Y ∈ hyperplanePencil 2 := by
      rw [mem_hyperplanePencil_iff_not_injective] at hpen ⊢
      intro hinj
      apply hpen
      have h1 : shiftMap 2 (-(2 * 1)) Z₀.1 + (1 / 2 : ℝ) • Z₀.2 = permAction σ.symm Y :=
        hEq.symm.trans hsym
      rw [h1]
      intro a b hab
      simp only [permAction_apply, Equiv.symm_symm] at hab
      exact σ.injective (hinj hab)
    rcases mem_hyperplanePencil_iff.mp hY_pen with ⟨i, j, hij, heq⟩
    rw [mem_fundamentalChamber_iff] at hYc
    exact ne_of_lt (hYc hij) heq
  · rw [mem_hardSphereTable_iff]
    push Not
    refine ⟨0, 1, by decide, ?_⟩
    simp

/-- For $N = 2$, $V = (-1, 0)$, and $t = 1$, the complement of
$\bigcup_{h \in W} h(c + t V)$ contains the open ball $B(0, 1/2)$ and therefore has strictly
positive Lebesgue measure (refuting the claim that its complement is a null set). -/
theorem erratum_section4_chamber_image_mismatch :
    let V : ConfigSpace 2 := vec2 (-1) 0
    (volume : Measure (ConfigSpace 2))
      (⋃ h : weylGroupA 2,
        weylAction 2 h '' ((fun X : ConfigSpace 2 => X + (1 : ℝ) • V) '' fundamentalChamber 2))ᶜ ≠
        0 := by
  intro V
  have hsub : Metric.ball (0 : ConfigSpace 2) (1 / 2) ⊆
      (⋃ h : weylGroupA 2,
        weylAction 2 h ''
          ((fun X : ConfigSpace 2 => X + (1 : ℝ) • V) '' fundamentalChamber 2))ᶜ := by
    intro Z hZ hmem
    rcases Set.mem_iUnion.mp hmem with ⟨h, _, ⟨Y, hYc, rfl⟩, hEq⟩
    rw [mem_fundamentalChamber_iff] at hYc
    have hY01 : Y 0 < Y 1 := hYc (by decide : (0 : Fin 2) < 1)
    obtain ⟨σ, rfl⟩ := (permMulEquivWeylGroupA 2).surjective h
    have hZ0 : |Z 0| < 1 / 2 := by
      have h := (PiLp.dist_apply_le Z 0 0).trans_lt (Metric.mem_ball.mp hZ)
      simpa [Real.dist_eq] using h
    have hZ1 : |Z 1| < 1 / 2 := by
      have h := (PiLp.dist_apply_le Z 0 1).trans_lt (Metric.mem_ball.mp hZ)
      simpa [Real.dist_eq] using h
    have hdiff_lt : |Z 0 - Z 1| < 1 := by
      have h1 := abs_lt.mp hZ0
      have h2 := abs_lt.mp hZ1
      rw [abs_lt]
      constructor <;> linarith
    have hEq0 : Z 0 = (Y + (1 : ℝ) • V) (σ.symm 0) := by
      have h := congrArg (fun W : ConfigSpace 2 => W 0) hEq.symm
      simpa [weylAction_perm, permAction_apply] using h
    have hEq1 : Z 1 = (Y + (1 : ℝ) • V) (σ.symm 1) := by
      have h := congrArg (fun W : ConfigSpace 2 => W 1) hEq.symm
      simpa [weylAction_perm, permAction_apply] using h
    have hne : σ.symm 0 ≠ σ.symm 1 := σ.symm.injective.ne (by decide)
    generalize ha : σ.symm 0 = a at hEq0 hne
    generalize hb : σ.symm 1 = b at hEq1 hne
    fin_cases a <;> fin_cases b
    · exact hne rfl
    · simp only [V, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
        vec2_zero, vec2_one] at hEq0 hEq1
      have hlt : Z 0 - Z 1 < -1 := by linarith
      linarith [(abs_lt.mp hdiff_lt).1]
    · simp only [V, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
        vec2_zero, vec2_one] at hEq0 hEq1
      have hgt : 1 < Z 0 - Z 1 := by linarith
      linarith [(abs_lt.mp hdiff_lt).2]
    · exact hne rfl
  have hpos : 0 < (volume : Measure (ConfigSpace 2)) (Metric.ball (0 : ConfigSpace 2) (1 / 2)) :=
    Metric.measure_ball_pos _ _ (by norm_num)
  exact ne_of_gt (lt_of_lt_of_le hpos (measure_mono hsub))

end

end Papers.arxiv_2311_00446
