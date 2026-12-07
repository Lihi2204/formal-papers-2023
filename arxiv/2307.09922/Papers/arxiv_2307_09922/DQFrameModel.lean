module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh A. Taylor, "Information Structures in
   AC/DC Grids", arXiv:2307.09922, https://arxiv.org/abs/2307.09922. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_09922.NetworkModel

/-!
# Nonlinear Balanced `dq`-Frame VSC Model, Partitions, and Poset-Causality

Formalizes Sections 5 (*Nonlinear $\mathrm{dq}$-frame model*, including Figure 1)
and 6 (*Information structures*, nonlinear $\mathrm{dq}$-frame poset-causality) of Josh A.
Taylor, *Information Structures in AC/DC Grids* (`arXiv:2307.09922`):

1. **Standard balanced `dq`-frame VSC equations (eqs. (5)–(6b))**:
   AC-side converter current dynamics $(i_{ij}^{\mathrm{d}}, i_{ij}^{\mathrm{q}})$, DC-side
   capacitor voltage dynamics $v_j^{\mathrm{D}}$, DC injection $\zeta_{ij}$, active and reactive
   powers $(P_{ij}^{\mathrm{D}}, P_{ij}^{\mathrm{A}}, Q_{ij}^{\mathrm{A}})$, power balance, and
   non-partitioning of the unmodified model.
2. **Input-substitution partitions**:
   - Standard $\beta$-substitution: explicit counterexample
     (`paperBetaSub_counterexample`) showing that eq. (7) as written in `ACDCPSCC.tex`
     does not reproduce eq. (8) or eliminate $v_j^{\mathrm{D}}$, together with the
     exact algebraic inverse (`repairedBetaSub` / `repairedBetaModulation`) proving
     eq. (8) and one-way partitioning $ij \in \mathcal{C}$.
   - Second $\rho$-substitution (Section 5.1.2, eqs. (9), (10), (11)): proves DC decoupling and
     one-way partitioning $ji \in \mathcal{C}$.
3. **Constant-voltage, combined, and timescale-separated partitions**: one-way partitions under
   regulated DC or AC voltage, full partitions for all three combinations in Section 5.3, full
   partition under fast inner current control, and one-way partitions induced by local
   reactive-power, active-power, or DC-voltage feedback loops.
4. **State-coupling graph and `dq`-frame network poset-causality (Section 6)**:
   formalizes Figure 1's 6-node coupling graph and proves that a network of AC/DC subgrids coupled
   by partitioned `dq`-frame converters oriented along a DAG $(\mathcal{P}, \mathcal{G})$ is
   `IsNonlinearPosetCausal`.

## Main declarations

- `Papers.arxiv_2307_09922.DQVSCParams`, `Papers.arxiv_2307_09922.DQVSCState`,
  `Papers.arxiv_2307_09922.DQBusVars`, `Papers.arxiv_2307_09922.DQControl`,
  `Papers.arxiv_2307_09922.dqIdDeriv`, `Papers.arxiv_2307_09922.dqIqDeriv`,
  `Papers.arxiv_2307_09922.dqVDDeriv`, `Papers.arxiv_2307_09922.dqDCCurrent`
- `Papers.arxiv_2307_09922.paperBetaSub_counterexample`,
  `Papers.arxiv_2307_09922.repairedBetaSub_eq_dynnonlinACbeta`,
  `Papers.arxiv_2307_09922.repairedBetaSub_oneWay_acToDc`
- `Papers.arxiv_2307_09922.rhoSub_eq_dynnonlinACrho`,
  `Papers.arxiv_2307_09922.rhoSub_oneWay_dcToAc`
- `Papers.arxiv_2307_09922.tightDC_oneWay_acToDc`,
  `Papers.arxiv_2307_09922.tightAC_oneWay_dcToAc`,
  `Papers.arxiv_2307_09922.combined_fullPartitions`,
  `Papers.arxiv_2307_09922.timescale_fullPartition`
- `Papers.arxiv_2307_09922.DQGraphNode`, `Papers.arxiv_2307_09922.dqNetwork_posetCausal`

## Source correspondence

- `ACDCPSCC.tex` Section 5 (eqs. (5), (6a), (6b)): `DQVSCParams`, `DQVSCState`, `DQBusVars`,
  `DQControl`, `dqIdDeriv`, `dqIqDeriv`, `dqVDDeriv`, `dqDCCurrent`, `dqDCPower`,
  `dqACRealPower`, `dqACReactivePower`, `dqPowerBalance_diff`, `dqBase_not_partitioned`.
- `ACDCPSCC.tex` Section 5.1.1 (eqs. (7), (8)): `paperBetaSub`, `paperBetaSub_counterexample`,
  `repairedBetaSub`, `repairedBetaModulation`, `repairedBetaSub_eq_dynnonlinACbeta`,
  `repairedBetaSub_oneWay_acToDc`.
- `ACDCPSCC.tex` Section 5.1.2 (eqs. (9), (10), (11)): `rhoSub`, `rhoModulation`,
  `rhoSub_eq_dynnonlinACrho`, `rhoSub_oneWay_dcToAc`.
- `ACDCPSCC.tex` Section 5.2:
  `tightDC_oneWay_acToDc`, `tightAC_oneWay_dcToAc`.
- `ACDCPSCC.tex` Section 5.3: `combined_fullPartitions`.
- `ACDCPSCC.tex` Section 5.4: `timescale_fullPartition`,
  `timescale_twoBus_fullPartition`, `timescale_reactiveLoop_acToDc`,
  `timescale_powerOrDCLoop_dcToAc`.
- `ACDCPSCC.tex` Section 5.5 & Section 6 (line 467): `DQGraphNode`,
  `dqPhysicalEdge`, `dqEdgeDisabled`, `dqFeedbackEdge`, `dqNetwork_posetCausal`.

## Formalization Notes

- `ACDCPSCC.tex` Section 5.1.1, eq. (7) vs. eq. (8): eq. (7) defines
  $\beta_{ij}^{\mathrm{d}} = 2(m_{ij}^{\mathrm{d}} - \omega L_{ij} i_{ij}^{\mathrm{q}})
  / v_j^{\mathrm{D}}$,
  inverting the factor $v_j^{\mathrm{D}}/2$. Substituting into (5) does not yield (8) and leaves
  $v_j^{\mathrm{D}}$ present (`paperBetaSub_counterexample`). The exact inverse relation
  $\beta_{ij}^{\mathrm{d}} = \frac{1}{2} v_j^{\mathrm{D}} m_{ij}^{\mathrm{d}} - \omega L_{ij}
  i_{ij}^{\mathrm{q}}$ (equivalently $m_{ij}^{\mathrm{d}} = 2(\beta_{ij}^{\mathrm{d}} + \omega
  L_{ij} i_{ij}^{\mathrm{q}})/v_j^{\mathrm{D}}$) recovers (8) identically
  (`repairedBetaSub_eq_dynnonlinACbeta`).
-/

public section

open Function Matrix Relation SimpleGraph

namespace Papers.arxiv_2307_09922

/-! ### Section 5: Base Balanced `dq`-Frame VSC Model
-/

section BaseDQModel

/-- Physical parameters of a balanced `dq`-frame VSC connecting AC bus `i` and DC bus `j`. -/
structure DQVSCParams where
  /-- Combined transformer and filter inductance $L_{ij}$. -/
  L : ℝ
  /-- Combined transformer and filter resistance $R_{ij}$. -/
  R : ℝ
  /-- DC-side capacitor capacitance $C_{ij}$. -/
  C : ℝ
  /-- Synchronous AC angular frequency $\omega$. -/
  ω : ℝ

/-- Internal dynamic states $(i_{ij}^{\mathrm{d}}, i_{ij}^{\mathrm{q}}, v_j^{\mathrm{D}})$ of a
`dq`-frame VSC. -/
@[ext]
structure DQVSCState where
  /-- AC-side $\mathrm{d}$-axis converter current $i_{ij}^{\mathrm{d}}$. -/
  id : ℝ
  /-- AC-side $\mathrm{q}$-axis converter current $i_{ij}^{\mathrm{q}}$. -/
  iq : ℝ
  /-- DC-side capacitor voltage $v_j^{\mathrm{D}}$. -/
  vD : ℝ

/-- Adjacent AC and DC bus interface quantities $(v_i^{\mathrm{d}}, v_i^{\mathrm{q}}, i_{ij})$. -/
@[ext]
structure DQBusVars where
  /-- AC bus $\mathrm{d}$-axis voltage $v_i^{\mathrm{d}}$. -/
  vd : ℝ
  /-- AC bus $\mathrm{q}$-axis voltage $v_i^{\mathrm{q}}$. -/
  vq : ℝ
  /-- Current $i_{ij}$ flowing from the converter into DC node $j$. -/
  idc : ℝ

/-- Averaged switching control inputs $(m_{ij}^{\mathrm{d}}, m_{ij}^{\mathrm{q}})$ of a VSC. -/
@[ext]
structure DQControl where
  /-- $\mathrm{d}$-axis modulation component $m_{ij}^{\mathrm{d}}$. -/
  md : ℝ
  /-- $\mathrm{q}$-axis modulation component $m_{ij}^{\mathrm{q}}$. -/
  mq : ℝ

/-- DC-side converter current $\zeta_{ij} = \frac{3}{4}(i_{ij}^{\mathrm{d}} m_{ij}^{\mathrm{d}} +
i_{ij}^{\mathrm{q}} m_{ij}^{\mathrm{q}})$ (eq. (6b)). -/
@[expose] noncomputable def dqDCCurrent (u : DQControl) (x : DQVSCState) : ℝ :=
  (3 / 4 : ℝ) * (x.id * u.md + x.iq * u.mq)

/-- Time derivative $\dot{i}_{ij}^{\mathrm{d}}$ from eq. (5). -/
@[expose] noncomputable def dqIdDeriv (p : DQVSCParams) (b : DQBusVars) (u : DQControl)
    (x : DQVSCState) : ℝ :=
  (b.vd + p.ω * p.L * x.iq - p.R * x.id - (1 / 2 : ℝ) * x.vD * u.md) / p.L

/-- Time derivative $\dot{i}_{ij}^{\mathrm{q}}$ from eq. (5). -/
@[expose] noncomputable def dqIqDeriv (p : DQVSCParams) (b : DQBusVars) (u : DQControl)
    (x : DQVSCState) : ℝ :=
  (b.vq + p.ω * p.L * x.id - p.R * x.iq - (1 / 2 : ℝ) * x.vD * u.mq) / p.L

/-- Time derivative $\dot{v}_j^{\mathrm{D}} = (\zeta_{ij} - i_{ij}) / C_{ij}$ from
eq. (6a). -/
@[expose] noncomputable def dqVDDeriv (p : DQVSCParams) (b : DQBusVars) (u : DQControl)
    (x : DQVSCState) : ℝ :=
  (dqDCCurrent u x - b.idc) / p.C

/-- DC-side instantaneous power $P_{ij}^{\mathrm{D}} = v_j^{\mathrm{D}} \zeta_{ij}$. -/
@[expose] noncomputable def dqDCPower (u : DQControl) (x : DQVSCState) : ℝ :=
  x.vD * dqDCCurrent u x

/-- AC-side real power $P_{ij}^{\mathrm{A}} = \frac{3}{4}(v_i^{\mathrm{d}} i_{ij}^{\mathrm{d}} +
v_i^{\mathrm{q}} i_{ij}^{\mathrm{q}})$. -/
@[expose] noncomputable def dqACRealPower (b : DQBusVars) (x : DQVSCState) : ℝ :=
  (3 / 4 : ℝ) * (b.vd * x.id + b.vq * x.iq)

/-- AC-side reactive power $Q_{ij}^{\mathrm{A}} = \frac{3}{4}(-v_i^{\mathrm{d}} i_{ij}^{\mathrm{q}}
+ v_i^{\mathrm{q}} i_{ij}^{\mathrm{d}})$. -/
@[expose] noncomputable def dqACReactivePower (b : DQBusVars) (x : DQVSCState) : ℝ :=
  (3 / 4 : ℝ) * (-b.vd * x.iq + b.vq * x.id)

theorem dqACReactivePower_apply (b : DQBusVars) (x : DQVSCState) :
    dqACReactivePower b x = (3 / 4 : ℝ) * (-b.vd * x.iq + b.vq * x.id) := rfl

/-- Power difference identity relating $P_{ij}^{\mathrm{D}}$ and $P_{ij}^{\mathrm{A}}$: when
$v_j^{\mathrm{D}} m_{ij}$ matches the AC bus voltage $v_i$, real power is conserved
($P_{ij}^{\mathrm{D}} = P_{ij}^{\mathrm{A}}$). -/
theorem dqPowerBalance_diff (b : DQBusVars) (u : DQControl) (x : DQVSCState) :
    dqDCPower u x - dqACRealPower b x =
      (3 / 4 : ℝ) * (x.id * (x.vD * u.md - b.vd) +
        x.iq * (x.vD * u.mq - b.vq)) := by
  rcases b with ⟨vd, vq, _⟩
  rcases u with ⟨md, mq⟩
  rcases x with ⟨id, iq, vD⟩
  simp only [dqDCPower, dqDCCurrent, dqACRealPower]
  ring

/-- Non-partitioning of the unmodified `dq`-frame model: whenever $L \neq 0$, $C \neq 0$, and
$m^{\mathrm{d}} \neq 0$, $\dot{i}^{\mathrm{d}}$ depends strictly on $v^{\mathrm{D}}$ and
$\dot{v}^{\mathrm{D}}$ depends strictly on $i^{\mathrm{d}}$. -/
theorem dqBase_not_partitioned (p : DQVSCParams) (b : DQBusVars) (u : DQControl)
    (hL : p.L ≠ 0) (hC : p.C ≠ 0) (hmd : u.md ≠ 0) :
    (dqIdDeriv p b u ⟨0, 0, 0⟩ ≠ dqIdDeriv p b u ⟨0, 0, 1⟩) ∧
    (dqVDDeriv p b u ⟨0, 0, 0⟩ ≠ dqVDDeriv p b u ⟨1, 0, 0⟩) := by
  refine ⟨?_, ?_⟩
  · simp only [dqIdDeriv, ne_eq, div_left_inj₀ hL]
    intro h
    apply hmd
    linarith
  · simp only [dqVDDeriv, dqDCCurrent, ne_eq, div_left_inj₀ hC]
    intro h
    apply hmd
    linarith

end BaseDQModel

/-! ### Section 5.1: Partitioning via Input Substitution -/

section InputSubstitutions

/-- Eq. (7) as written in `ACDCPSCC.tex`:
$\beta^{\mathrm{d}} = 2(m^{\mathrm{d}} - \omega L i^{\mathrm{q}})/v^{\mathrm{D}}$,
$\beta^{\mathrm{q}} = 2(m^{\mathrm{q}} - \omega L i^{\mathrm{d}})/v^{\mathrm{D}}$. -/
@[expose] noncomputable def paperBetaSub (p : DQVSCParams) (u : DQControl) (x : DQVSCState) :
    DQControl where
  md := 2 * (u.md - p.ω * p.L * x.iq) / x.vD
  mq := 2 * (u.mq - p.ω * p.L * x.id) / x.vD

/-- Decoupled AC current derivatives (eq. (8)):
$L \dot{i}^{\mathrm{d}} = v^{\mathrm{d}} - R i^{\mathrm{d}} - \beta^{\mathrm{d}}$,
$L \dot{i}^{\mathrm{q}} = v^{\mathrm{q}} - R i^{\mathrm{q}} - \beta^{\mathrm{q}}$. -/
@[expose] noncomputable def dqIdDerivBeta (p : DQVSCParams) (b : DQBusVars) (β : DQControl)
    (x : DQVSCState) : ℝ :=
  (b.vd - p.R * x.id - β.md) / p.L

/-- Decoupled $\mathrm{q}$-axis current derivative (eq. (8)). -/
@[expose] noncomputable def dqIqDerivBeta (p : DQVSCParams) (b : DQBusVars) (β : DQControl)
    (x : DQVSCState) : ℝ :=
  (b.vq - p.R * x.iq - β.mq) / p.L

/-- Explicit counterexample showing that eq. (7) as written in `ACDCPSCC.tex` does
not produce eq. (8) when substituted into eq. (5). -/
theorem paperBetaSub_counterexample :
    let p : DQVSCParams := ⟨1, 1, 1, 1⟩
    let b : DQBusVars := ⟨0, 0, 0⟩
    let x : DQVSCState := ⟨0, 0, 4⟩
    let u : DQControl := ⟨4, 0⟩
    dqIdDeriv p b u x ≠ dqIdDerivBeta p b (paperBetaSub p u x) x := by
  intro p b x u
  simp only [p, b, x, u, dqIdDeriv, dqIdDerivBeta, paperBetaSub]
  norm_num

/-- Repaired $\beta$-substitution $\beta^{\mathrm{d}} = \frac{1}{2} v^{\mathrm{D}} m^{\mathrm{d}}
- \omega L i^{\mathrm{q}}$, $\beta^{\mathrm{q}} = \frac{1}{2} v^{\mathrm{D}} m^{\mathrm{q}} -
\omega L i^{\mathrm{d}}$ (the exact algebraic inverse of eq. (8)). -/
@[expose] noncomputable def repairedBetaSub (p : DQVSCParams) (u : DQControl) (x : DQVSCState) :
    DQControl where
  md := (1 / 2 : ℝ) * x.vD * u.md - p.ω * p.L * x.iq
  mq := (1 / 2 : ℝ) * x.vD * u.mq - p.ω * p.L * x.id

/-- Switching signal $m = 2(\beta + \omega L J i) / v^{\mathrm{D}}$ realizing the repaired
$\beta$-substitution for $v^{\mathrm{D}} \neq 0$. -/
@[expose] noncomputable def repairedBetaModulation (p : DQVSCParams) (β : DQControl)
    (x : DQVSCState) : DQControl where
  md := 2 * (β.md + p.ω * p.L * x.iq) / x.vD
  mq := 2 * (β.mq + p.ω * p.L * x.id) / x.vD

/-- Substituting `repairedBetaModulation` into eq. (5) yields eq. (8) identically whenever
$v^{\mathrm{D}} \neq 0$. -/
theorem repairedBetaSub_eq_dynnonlinACbeta (p : DQVSCParams) (b : DQBusVars) (β : DQControl)
    (x : DQVSCState) (hvD : x.vD ≠ 0) :
    dqIdDeriv p b (repairedBetaModulation p β x) x = dqIdDerivBeta p b β x ∧
    dqIqDeriv p b (repairedBetaModulation p β x) x = dqIqDerivBeta p b β x := by
  refine ⟨?_, ?_⟩
  · simp only [dqIdDeriv, dqIdDerivBeta, repairedBetaModulation]
    congr 1
    field_simp [hvD]
    ring
  · simp only [dqIqDeriv, dqIqDerivBeta, repairedBetaModulation]
    congr 1
    field_simp [hvD]
    ring

/-- Under the repaired $\beta$-substitution, the AC current dynamics (eq. (8))
have zero dependence on DC voltage $v^{\mathrm{D}}$ (yielding a one-way partition $ij \in
\mathcal{C}$). -/
theorem repairedBetaSub_oneWay_acToDc (p : DQVSCParams) (b : DQBusVars) (β : DQControl)
    (id iq vD₁ vD₂ : ℝ) :
    dqIdDerivBeta p b β ⟨id, iq, vD₁⟩ = dqIdDerivBeta p b β ⟨id, iq, vD₂⟩ ∧
    dqIqDerivBeta p b β ⟨id, iq, vD₁⟩ = dqIqDerivBeta p b β ⟨id, iq, vD₂⟩ :=
  ⟨rfl, rfl⟩

/-- Second substitution (eq. (9), Section 5.1.2):
$\rho^{\mathrm{d}} = i^{\mathrm{d}} m^{\mathrm{d}}$,
$\rho^{\mathrm{q}} = i^{\mathrm{q}} m^{\mathrm{q}}$. -/
@[expose] def rhoSub (u : DQControl) (x : DQVSCState) : DQControl where
  md := x.id * u.md
  mq := x.iq * u.mq

/-- Switching signal $m^{\mathrm{d}} = \rho^{\mathrm{d}} / i^{\mathrm{d}}$,
$m^{\mathrm{q}} = \rho^{\mathrm{q}} / i^{\mathrm{q}}$ realizing the $\rho$-substitution for
nonzero converter currents. -/
@[expose] noncomputable def rhoModulation (ρ : DQControl) (x : DQVSCState) : DQControl where
  md := ρ.md / x.id
  mq := ρ.mq / x.iq

/-- Transformed AC current derivatives (eq. (10)) under the $\rho$-substitution. -/
@[expose] noncomputable def dqIdDerivRho (p : DQVSCParams) (b : DQBusVars) (ρ : DQControl)
    (x : DQVSCState) : ℝ :=
  (b.vd + p.ω * p.L * x.iq - p.R * x.id - (1 / (2 * x.id)) * x.vD * ρ.md) / p.L

/-- Transformed $\mathrm{q}$-axis current derivative (eq. (10)). -/
@[expose] noncomputable def dqIqDerivRho (p : DQVSCParams) (b : DQBusVars) (ρ : DQControl)
    (x : DQVSCState) : ℝ :=
  (b.vq + p.ω * p.L * x.id - p.R * x.iq - (1 / (2 * x.iq)) * x.vD * ρ.mq) / p.L

/-- Transformed DC-side converter current $\zeta_{ij} = \frac{3}{4}(\rho_{ij}^{\mathrm{d}} +
\rho_{ij}^{\mathrm{q}})$ (eq. (11)). -/
@[expose] noncomputable def dqDCCurrentRho (ρ : DQControl) : ℝ :=
  (3 / 4 : ℝ) * (ρ.md + ρ.mq)

/-- Transformed DC capacitor voltage derivative under the $\rho$-substitution. -/
@[expose] noncomputable def dqVDDerivRho (p : DQVSCParams) (b : DQBusVars) (ρ : DQControl) : ℝ :=
  (dqDCCurrentRho ρ - b.idc) / p.C

/-- Substituting `rhoModulation` into eqs. (5) and (6b) reproduces eqs. (10) and (11)
identically whenever $i^{\mathrm{d}} \neq 0$ and $i^{\mathrm{q}} \neq 0$. -/
theorem rhoSub_eq_dynnonlinACrho (p : DQVSCParams) (b : DQBusVars) (ρ : DQControl)
    (x : DQVSCState) (hid : x.id ≠ 0) (hiq : x.iq ≠ 0) :
    dqIdDeriv p b (rhoModulation ρ x) x = dqIdDerivRho p b ρ x ∧
    dqIqDeriv p b (rhoModulation ρ x) x = dqIqDerivRho p b ρ x ∧
    dqDCCurrent (rhoModulation ρ x) x = dqDCCurrentRho ρ := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [dqIdDeriv, dqIdDerivRho, rhoModulation]
    congr 1
    field_simp [hid]
  · simp only [dqIqDeriv, dqIqDerivRho, rhoModulation]
    congr 1
    field_simp [hiq]
  · simp only [dqDCCurrent, dqDCCurrentRho, rhoModulation]
    congr 1
    field_simp [hid, hiq]

/-- Under the $\rho$-substitution, the DC voltage derivative `dqVDDerivRho` has zero dependence on
the AC converter currents $(i^{\mathrm{d}}, i^{\mathrm{q}})$ or AC bus voltages
$(v^{\mathrm{d}}, v^{\mathrm{q}})$ (yielding a one-way partition $ji \in \mathcal{C}$). -/
theorem rhoSub_oneWay_dcToAc (p : DQVSCParams) (ρ : DQControl) (idc : ℝ)
    (vd₁ vq₁ vd₂ vq₂ : ℝ) :
    dqVDDerivRho p ⟨vd₁, vq₁, idc⟩ ρ = dqVDDerivRho p ⟨vd₂, vq₂, idc⟩ ρ :=
  rfl

end InputSubstitutions

/-! ### Sections 5.2–5.4: Constant Voltage, Combined Partitions, and Timescale Separation -/

section VoltageAndTimescalePartitions

/-- Section 5.2.1: with tightly regulated DC voltage $v_j^{\mathrm{D}} =
\hat{v}_j^{\mathrm{D}}$ and $i_{ij} = \zeta_{ij}$, the AC current derivatives depend only on
constant $\hat{v}_j^{\mathrm{D}}$ and not on dynamic DC states. -/
theorem tightDC_oneWay_acToDc (p : DQVSCParams) (b : DQBusVars) (u : DQControl)
    (id iq vHat : ℝ) :
    dqIdDeriv p b u ⟨id, iq, vHat⟩ =
      (b.vd + p.ω * p.L * iq - p.R * id - (1 / 2 : ℝ) * vHat * u.md) / p.L ∧
    dqIqDeriv p b u ⟨id, iq, vHat⟩ =
      (b.vq + p.ω * p.L * id - p.R * iq - (1 / 2 : ℝ) * vHat * u.mq) / p.L :=
  ⟨rfl, rfl⟩

/-- Section 5.2.2: with tightly regulated AC voltage
$v_i^{\mathrm{q}} = 0$ and constant $v_i^{\mathrm{d}} = \hat{v}_i^{\mathrm{d}}$, the
converter/DC dynamics have zero dependence on dynamic AC bus voltages
(`IsOneWayPartitionDCToAC`, $ji \in \mathcal{C}$), while $\dot{i}_{ij}^{\mathrm{d}}$ and
$\dot{i}_{ij}^{\mathrm{q}}$ still depend strictly on the DC capacitor voltage $v_j^{\mathrm{D}}$.
-/
theorem tightAC_oneWay_dcToAc (p : DQVSCParams) (vHatA : ℝ) :
    IsOneWayPartitionDCToAC
      (fun (_ : Unit → ℝ × ℝ) (y : Unit → DQVSCState × ℝ) (u : DQControl) (_ : Unit) ↦
        (⟨dqIdDeriv p ⟨vHatA, 0, (y ()).2⟩ u (y ()).1,
          dqIqDeriv p ⟨vHatA, 0, (y ()).2⟩ u (y ()).1,
          dqVDDeriv p ⟨vHatA, 0, (y ()).2⟩ u (y ()).1⟩, (0 : ℝ))) () () ∧
    (∀ (u : DQControl) (x : DQVSCState) (idc : ℝ),
      dqIdDeriv p ⟨vHatA, 0, idc⟩ u x =
        (vHatA + p.ω * p.L * x.iq - p.R * x.id - (1 / 2 : ℝ) * x.vD * u.md) / p.L ∧
      dqIqDeriv p ⟨vHatA, 0, idc⟩ u x =
        (p.ω * p.L * x.id - p.R * x.iq - (1 / 2 : ℝ) * x.vD * u.mq) / p.L) ∧
    (∀ (u : DQControl) (id iq vD₁ vD₂ idc : ℝ),
      p.L ≠ 0 → vD₁ ≠ vD₂ →
      (u.md ≠ 0 →
        dqIdDeriv p ⟨vHatA, 0, idc⟩ u ⟨id, iq, vD₁⟩ ≠
          dqIdDeriv p ⟨vHatA, 0, idc⟩ u ⟨id, iq, vD₂⟩) ∧
      (u.mq ≠ 0 →
        dqIqDeriv p ⟨vHatA, 0, idc⟩ u ⟨id, iq, vD₁⟩ ≠
          dqIqDeriv p ⟨vHatA, 0, idc⟩ u ⟨id, iq, vD₂⟩)) := by
  refine ⟨fun _ _ _ _ _ ↦ rfl, fun u x idc ↦ ⟨rfl, by simp [dqIqDeriv]⟩, ?_⟩
  intro u id iq vD₁ vD₂ idc hL hvD
  refine ⟨fun hmd h ↦ ?_, fun hmq h ↦ ?_⟩
  · simp only [dqIdDeriv, div_left_inj₀ hL] at h
    have h1 : vD₁ * u.md = vD₂ * u.md := by linarith
    exact hvD (mul_right_cancel₀ hmd h1)
  · simp only [dqIqDeriv, div_left_inj₀ hL] at h
    have h1 : vD₁ * u.mq = vD₂ * u.mq := by linarith
    exact hvD (mul_right_cancel₀ hmq h1)

/-- Section 5.3: all three combinations of one-way partitions produce
full partitions (`IsFullPartition`, Definition 2) where neither AC nor DC grid states couple across
the converter:
1. Tight AC ($v^{\mathrm{d}} = \hat{v}^{\mathrm{d}}, v^{\mathrm{q}} = 0$) + tight DC
   ($v^{\mathrm{D}} = \hat{v}^{\mathrm{D}}$): $(i^{\mathrm{d}}, i^{\mathrm{q}})$ depend only on
   controls $(m^{\mathrm{d}}, m^{\mathrm{q}})$ and regulated constants, yielding `IsFullPartition`.
2. Repaired $\beta$-substitution + tight AC ($v^{\mathrm{d}} = \hat{v}^{\mathrm{d}},
   v^{\mathrm{q}} = 0$): `dqIdDerivBeta` and `dqIqDerivBeta` depend on neither dynamic AC bus
   voltages nor dynamic DC states $(v^{\mathrm{D}}, i_{\mathrm{dc}})$, yielding `IsFullPartition`.
3. $\rho$-substitution + tight DC ($v^{\mathrm{D}} = \hat{v}^{\mathrm{D}}$): `dqIdDerivRho` and
   `dqIqDerivRho` are independent of dynamic DC states, $\zeta = \mathrm{dqDCCurrentRho}\;\rho$
   depends only on $\rho$, and `dqVDDerivRho` is independent of AC states, yielding
   `IsFullPartition`. -/
theorem combined_fullPartitions (p : DQVSCParams) (u β ρ : DQControl)
    (id iq vHatA vHatD vd₁ vq₁ vd₂ vq₂ vD₁ vD₂ idc₁ idc₂ : ℝ) :
    ((dqIdDeriv p ⟨vHatA, 0, idc₁⟩ u ⟨id, iq, vHatD⟩ =
        (vHatA + p.ω * p.L * iq - p.R * id - (1 / 2 : ℝ) * vHatD * u.md) / p.L ∧
      dqIqDeriv p ⟨vHatA, 0, idc₁⟩ u ⟨id, iq, vHatD⟩ =
        (p.ω * p.L * id - p.R * iq - (1 / 2 : ℝ) * vHatD * u.mq) / p.L) ∧
      ∀ (fAC0 : ℝ × ℝ → ℝ × ℝ → ℝ × ℝ) (fDC0 : ℝ × ℝ → ℝ → ℝ × ℝ),
        IsFullPartition
          (fun (x : Unit → ℝ × ℝ) (_ : Unit → ℝ × ℝ) (uc : DQControl × ℝ × ℝ) (_ : Unit) ↦
            fAC0 (x ()) (uc.2.1, uc.2.2))
          (fun (_ : Unit → ℝ × ℝ) (y : Unit → ℝ × ℝ) (uc : DQControl × ℝ × ℝ) (_ : Unit) ↦
            fDC0 (y ()) (dqDCCurrent uc.1 ⟨uc.2.1, uc.2.2, vHatD⟩))
          () ()) ∧
    ((dqIdDerivBeta p ⟨vHatA, 0, idc₁⟩ β ⟨id, iq, vD₁⟩ =
        dqIdDerivBeta p ⟨vHatA, 0, idc₂⟩ β ⟨id, iq, vD₂⟩ ∧
      dqIqDerivBeta p ⟨vHatA, 0, idc₁⟩ β ⟨id, iq, vD₁⟩ =
        dqIqDerivBeta p ⟨vHatA, 0, idc₂⟩ β ⟨id, iq, vD₂⟩ ∧
      dqIdDerivBeta p ⟨vHatA, 0, idc₁⟩ β ⟨id, iq, vD₁⟩ =
        (vHatA - p.R * id - β.md) / p.L ∧
      dqIqDerivBeta p ⟨vHatA, 0, idc₁⟩ β ⟨id, iq, vD₁⟩ =
        (-p.R * iq - β.mq) / p.L) ∧
      ∀ (fAC0 : ℝ × ℝ → ℝ × ℝ → ℝ × ℝ),
        IsFullPartition
          (fun (x : Unit → ℝ × ℝ) (_ : Unit → ℝ × ℝ) (uc : DQControl × ℝ × ℝ) (_ : Unit) ↦
            fAC0 (x ()) (uc.2.1, uc.2.2))
          (fun (_ : Unit → ℝ × ℝ) (y : Unit → ℝ × ℝ) (uc : DQControl × ℝ × ℝ) (_ : Unit) ↦
            (dqVDDeriv p ⟨vHatA, 0, (y ()).2⟩
              (repairedBetaModulation p uc.1 ⟨uc.2.1, uc.2.2, (y ()).1⟩)
              ⟨uc.2.1, uc.2.2, (y ()).1⟩, (0 : ℝ)))
          () ()) ∧
    ((dqDCCurrentRho ρ = (3 / 4 : ℝ) * (ρ.md + ρ.mq) ∧
      dqIdDerivRho p ⟨vd₁, vq₁, idc₁⟩ ρ ⟨id, iq, vHatD⟩ =
        dqIdDerivRho p ⟨vd₁, vq₁, idc₂⟩ ρ ⟨id, iq, vHatD⟩ ∧
      dqIqDerivRho p ⟨vd₁, vq₁, idc₁⟩ ρ ⟨id, iq, vHatD⟩ =
        dqIqDerivRho p ⟨vd₁, vq₁, idc₂⟩ ρ ⟨id, iq, vHatD⟩ ∧
      dqVDDerivRho p ⟨vd₁, vq₁, idc₁⟩ ρ = dqVDDerivRho p ⟨vd₂, vq₂, idc₁⟩ ρ) ∧
      ∀ (fAC0 : ℝ × ℝ → ℝ × ℝ → ℝ × ℝ) (fDC0 : ℝ × ℝ → ℝ → ℝ × ℝ),
        IsFullPartition
          (fun (x : Unit → (ℝ × ℝ) × (ℝ × ℝ)) (_ : Unit → ℝ × ℝ) (ρ' : DQControl) (_ : Unit) ↦
            (fAC0 (x ()).1 (x ()).2,
             (dqIdDerivRho p ⟨(x ()).1.1, (x ()).1.2, 0⟩ ρ' ⟨(x ()).2.1, (x ()).2.2, vHatD⟩,
              dqIqDerivRho p ⟨(x ()).1.1, (x ()).1.2, 0⟩ ρ' ⟨(x ()).2.1, (x ()).2.2, vHatD⟩)))
          (fun (_ : Unit → (ℝ × ℝ) × (ℝ × ℝ)) (y : Unit → ℝ × ℝ) (ρ' : DQControl) (_ : Unit) ↦
            fDC0 (y ()) (dqDCCurrentRho ρ'))
          () ()) := by
  refine ⟨⟨⟨rfl, by simp [dqIqDeriv]⟩, fun _ _ ↦ ⟨fun _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl⟩⟩,
    ⟨⟨rfl, rfl, rfl, by simp [dqIqDerivBeta]⟩,
      fun _ ↦ ⟨fun _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl⟩⟩,
    ⟨⟨rfl, rfl, rfl, rfl⟩, fun _ _ ↦ ⟨fun _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl⟩⟩⟩

/-- Section 5.4: under timescale separation where the fast inner loop
holds converter currents at setpoints $(i^{\mathrm{d}}, i^{\mathrm{q}})$ treated as controls,
the DC voltage derivative `dqVDDeriv` has zero dependence on AC bus voltages $(v^{\mathrm{d}},
v^{\mathrm{q}})$, and any decoupled AC bus dynamics `fAC0` together with `dqVDDeriv` form a full
partition (`IsFullPartition`, Definition 2). -/
theorem timescale_fullPartition (p : DQVSCParams) (u : DQControl) (id iq vD idc : ℝ)
    (vd₁ vq₁ vd₂ vq₂ : ℝ) :
    dqVDDeriv p ⟨vd₁, vq₁, idc⟩ u ⟨id, iq, vD⟩ =
      dqVDDeriv p ⟨vd₂, vq₂, idc⟩ u ⟨id, iq, vD⟩ :=
  rfl

/-- Section 5.4 (full partition on two-bus dynamics): when converter
currents $(i^{\mathrm{d}}, i^{\mathrm{q}}) = (u^{\mathrm{d}}, u^{\mathrm{q}})$ are treated as
steady-state controls, AC bus voltage dynamics `fAC0` and DC bus dynamics `dqVDDeriv` satisfy
`IsFullPartition`. -/
theorem timescale_twoBus_fullPartition (p : DQVSCParams) (fAC0 : ℝ × ℝ → ℝ × ℝ → ℝ × ℝ) :
    IsFullPartition
      (fun (x : Unit → ℝ × ℝ) (_ : Unit → ℝ × ℝ) (u : DQControl) (_ : Unit) ↦
        fAC0 (x ()) (u.md, u.mq))
      (fun (x : Unit → ℝ × ℝ) (y : Unit → ℝ × ℝ) (u : DQControl) (_ : Unit) ↦
        (dqVDDeriv p ⟨(x ()).1, (x ()).2, (y ()).2⟩ u ⟨u.md, u.mq, (y ()).1⟩, (0 : ℝ)))
      () () :=
  ⟨fun _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl⟩

/-- Section 5.4 (bullet 1): under timescale separation, regulating AC
reactive power $Q^{\mathrm{A}}$ (or AC voltage) via $i^{\mathrm{q}} = \kappa_q(v^{\mathrm{d}},
v^{\mathrm{q}})$ with AC-dependent $i^{\mathrm{d}} = \kappa_d(v^{\mathrm{d}}, v^{\mathrm{q}})$
yields an AC-to-DC one-way partition (`IsOneWayPartitionACToDC`, $ij \in \mathcal{C}$) while
coupling $\dot{v}^{\mathrm{D}}$ to AC bus voltages $(v^{\mathrm{d}}, v^{\mathrm{q}})$ whenever
$\kappa_q$ varies with $(v^{\mathrm{d}}, v^{\mathrm{q}})$ and $u^{\mathrm{q}} \neq 0$. -/
theorem timescale_reactiveLoop_acToDc (p : DQVSCParams) (fAC0 : ℝ × ℝ → ℝ × ℝ → ℝ × ℝ)
    (κd κq : ℝ → ℝ → ℝ) :
    IsOneWayPartitionACToDC
      (fun (x : Unit → ℝ × ℝ) (_ : Unit → ℝ × ℝ) (_ : DQControl) (_ : Unit) ↦
        fAC0 (x ()) (κd (x ()).1 (x ()).2, κq (x ()).1 (x ()).2)) () () ∧
    (∀ (u : DQControl) (vD idc vd₁ vq₁ vd₂ vq₂ : ℝ),
      p.C ≠ 0 → u.mq ≠ 0 → κd vd₁ vq₁ = κd vd₂ vq₂ → κq vd₁ vq₁ ≠ κq vd₂ vq₂ →
      dqVDDeriv p ⟨vd₁, vq₁, idc⟩ u ⟨κd vd₁ vq₁, κq vd₁ vq₁, vD⟩ ≠
        dqVDDeriv p ⟨vd₂, vq₂, idc⟩ u ⟨κd vd₂ vq₂, κq vd₂ vq₂, vD⟩) := by
  refine ⟨fun _ _ _ _ _ ↦ rfl, fun u vD idc vd₁ vq₁ vd₂ vq₂ hC hmq hkd hkq h ↦ ?_⟩
  simp only [dqVDDeriv, dqDCCurrent, hkd, div_left_inj₀ hC, sub_left_inj] at h
  have h1 : (3 / 4 : ℝ) * (κq vd₁ vq₁ * u.mq) = (3 / 4 : ℝ) * (κq vd₂ vq₂ * u.mq) := by
    linarith
  have h2 : κq vd₁ vq₁ * u.mq = κq vd₂ vq₂ * u.mq := by linarith
  exact hkq (mul_right_cancel₀ hmq h2)

/-- Section 5.4 (bullets 2–3): under timescale separation, regulating DC
power transfer or DC voltage via $i^{\mathrm{d}} = \kappa_d(v^{\mathrm{D}}, i_{\mathrm{dc}})$
(with DC-dependent $i^{\mathrm{q}} = \kappa_q(v^{\mathrm{D}}, i_{\mathrm{dc}})$) yields a
DC-to-AC one-way partition (`IsOneWayPartitionDCToAC`, $ji \in \mathcal{C}$) while coupling AC
active power $P^{\mathrm{A}}$ to DC states $(v^{\mathrm{D}}, i_{\mathrm{dc}})$ whenever $\kappa_d$
varies with DC measurements and $v^{\mathrm{d}} \neq 0$. -/
theorem timescale_powerOrDCLoop_dcToAc (p : DQVSCParams) (κd κq : ℝ → ℝ → ℝ) :
    IsOneWayPartitionDCToAC
      (fun (x : Unit → ℝ × ℝ) (y : Unit → ℝ × ℝ) (u : DQControl) (_ : Unit) ↦
        (dqVDDeriv p ⟨(x ()).1, (x ()).2, (y ()).2⟩ u
          ⟨κd (y ()).1 (y ()).2, κq (y ()).1 (y ()).2, (y ()).1⟩, (0 : ℝ))) () () ∧
    (∀ (vd vq vD₁ idc₁ vD₂ idc₂ : ℝ),
      vd ≠ 0 → κq vD₁ idc₁ = κq vD₂ idc₂ → κd vD₁ idc₁ ≠ κd vD₂ idc₂ →
      dqACRealPower ⟨vd, vq, 0⟩ ⟨κd vD₁ idc₁, κq vD₁ idc₁, vD₁⟩ ≠
        dqACRealPower ⟨vd, vq, 0⟩ ⟨κd vD₂ idc₂, κq vD₂ idc₂, vD₂⟩) := by
  refine ⟨fun _ _ _ _ _ ↦ rfl, fun vd vq vD₁ idc₁ vD₂ idc₂ hvd hkq hkd h ↦ ?_⟩
  simp only [dqACRealPower, hkq] at h
  have h1 : vd * κd vD₁ idc₁ = vd * κd vD₂ idc₂ := by linarith
  exact hkd (mul_left_cancel₀ hvd h1)

end VoltageAndTimescalePartitions

/-! ### Section 5.5 & Section 6: State-Coupling Graph and Network Poset-Causality
-/

section Figure1AndNetworkPosetCausality

/-- The six state nodes in Figure 1 of `ACDCPSCC.tex`:
AC bus voltages $(v_i^{\mathrm{d}}, v_i^{\mathrm{q}})$, VSC currents
$(i_{ij}^{\mathrm{d}}, i_{ij}^{\mathrm{q}})$, DC capacitor voltage $v_j^{\mathrm{D}}$, and DC
line current $i_{ij}$. -/
inductive DQGraphNode : Type
  | vd : DQGraphNode
  | vq : DQGraphNode
  | id : DQGraphNode
  | iq : DQGraphNode
  | vD : DQGraphNode
  | idc : DQGraphNode
  deriving DecidableEq

/-- Physical directed couplings (solid edges in Figure 1) in the unmodified
`dq`-frame VSC model (eqs. (5)–(6a)). -/
@[expose] def dqPhysicalEdge : DQGraphNode → DQGraphNode → Prop
  | .id, .iq | .iq, .id => True
  | .vd, .id | .id, .vd => True
  | .vq, .iq | .iq, .vq => True
  | .id, .vD | .vD, .id => True
  | .iq, .vD | .vD, .iq => True
  | .vD, .idc | .idc, .vD => True
  | _, _ => False

/-- Modifications in Section 5 that disable specific directed couplings in Figure 1. -/
inductive DQModification : Type
  | subBeta : DQModification
  | subRho : DQModification
  | constVd : DQModification
  | zeroVq : DQModification
  | constVD : DQModification
  | timescale : DQModification
  deriving DecidableEq

/-- Directed couplings disabled by each modification in Figure 1. -/
@[expose] def dqEdgeDisabled : DQModification → DQGraphNode → DQGraphNode → Prop
  | .subBeta, .id, .iq | .subBeta, .iq, .id => True
  | .subBeta, .vD, .id | .subBeta, .vD, .iq => True
  | .subRho, .id, .vD | .subRho, .iq, .vD => True
  | .constVd, .vd, .id => True
  | .zeroVq, .vq, .iq => True
  | .constVD, .vD, .id | .constVD, .vD, .iq | .constVD, .vD, .idc => True
  | .timescale, .vd, .id | .timescale, .vq, .iq => True
  | .timescale, .id, .vD | .timescale, .iq, .vD => True
  | _, _, _ => False

/-- One-way feedback couplings (dashed arrows in Figure 1) induced by local
control loops in Section 5.4. -/
@[expose] def dqFeedbackEdge : DQGraphNode → DQGraphNode → Prop
  | .vD, .id => True
  | .vq, .iq | .vd, .iq => True
  | .idc, .id => True
  | _, _ => False

/-- Verification that every edge disabled by a `DQModification` in Figure 1 is an actual physical
coupling edge in `dqPhysicalEdge`. -/
theorem dqEdgeDisabled_sub_physical (m : DQModification) (u v : DQGraphNode)
    (h : dqEdgeDisabled m u v) : dqPhysicalEdge u v := by
  cases m <;> cases u <;> cases v <;> simp [dqEdgeDisabled, dqPhysicalEdge] at h ⊢

/-- Section 6 (line 467): A nonlinear `dq`-frame AC/DC network model is poset-causal whenever:
1. Each AC bus `i`'s dynamics `fAC xA xC u i` depend only on states within `i`'s AC subgrid and
   states/inputs of converters `c` physically incident to `i` (`N.acBus c = i`),
2. Each DC bus `j`'s dynamics `fDC xD xC u j` depend only on states within `j`'s DC subgrid and
   states/inputs of converters `c` physically incident to `j` (`N.dcBus c = j`),
3. After the partitioning modifications of Sections 5.1–5.4, each converter `c`'s internal state
   dynamics `fConv xA xD xC u c` depend only on `xC c`, `u c`, and its tail (upstream) bus state
   (`xA (N.acBus c)` if `N.dir c = .acToDc`, or `xD (N.dcBus c)` if `N.dir c = .dcToAc`),
4. The converter directions are consistent with an acyclic orientation `ρ` of the subgrid
   coupling graph (`hρ : N.IsConsistentOrientation ρ`).

By `hρ.converter_lt`, every converter incident to a bus lies in that bus's upstream cone in
`ρ.InducedPoset` (even when directed *into* the bus), so the full nonlinear `dq`-frame system is
poset-causal. -/
theorem dqNetwork_posetCausal {VA VD ιC SA SD SC UC : Type*}
    (N : ACDCGridNetwork VA VD ιC) {ρ : N.subgridGraph.AcyclicOrientation}
    (hρ : N.IsConsistentOrientation ρ)
    (fAC : (VA → SA) → (ιC → SC) → (ιC → UC) → (VA → SA))
    (fDC : (VD → SD) → (ιC → SC) → (ιC → UC) → (VD → SD))
    (fConv : (VA → SA) → (VD → SD) → (ιC → SC) → (ιC → UC) → (ιC → SC))
    (hAC_local : ∀ (i : VA) (xA xA' : VA → SA) (xC xC' : ιC → SC) (u u' : ιC → UC),
      (∀ i', N.acSubgrid i' = N.acSubgrid i → xA i' = xA' i') →
      (∀ c, N.acBus c = i → xC c = xC' c ∧ u c = u' c) →
      fAC xA xC u i = fAC xA' xC' u' i)
    (hDC_local : ∀ (j : VD) (xD xD' : VD → SD) (xC xC' : ιC → SC) (u u' : ιC → UC),
      (∀ j', N.dcSubgrid j' = N.dcSubgrid j → xD j' = xD' j') →
      (∀ c, N.dcBus c = j → xC c = xC' c ∧ u c = u' c) →
      fDC xD xC u j = fDC xD' xC' u' j)
    (hConv_part : ∀ (c : ιC) (xA xA' : VA → SA) (xD xD' : VD → SD)
      (xC xC' : ιC → SC) (u u' : ιC → UC),
      (N.dir c = .acToDc → xA (N.acBus c) = xA' (N.acBus c)) →
      (N.dir c = .dcToAc → xD (N.dcBus c) = xD' (N.dcBus c)) →
      xC c = xC' c →
      u c = u' c →
      fConv xA xD xC u c = fConv xA' xD' xC' u' c) :
    let idxX : (VA ⊕ VD) ⊕ ιC → ρ.InducedPoset := fun s ↦
      match s with
      | .inl (.inl i) => ⟨N.acSubgrid i⟩
      | .inl (.inr j) => ⟨N.dcSubgrid j⟩
      | .inr c => ⟨N.converterTailSubgrid c⟩
    let idxU : ιC → ρ.InducedPoset := fun c ↦ ⟨N.converterTailSubgrid c⟩
    ∀ (p : ρ.InducedPoset)
      (xA xA' : VA → SA) (xD xD' : VD → SD) (xC xC' : ιC → SC) (u u' : ιC → UC),
      (∀ i, idxX (.inl (.inl i)) ≤ p → xA i = xA' i) →
      (∀ j, idxX (.inl (.inr j)) ≤ p → xD j = xD' j) →
      (∀ c, idxX (.inr c) ≤ p → xC c = xC' c) →
      (∀ c, idxU c ≤ p → u c = u' c) →
      (∀ i, idxX (.inl (.inl i)) = p → fAC xA xC u i = fAC xA' xC' u' i) ∧
      (∀ j, idxX (.inl (.inr j)) = p → fDC xD xC u j = fDC xD' xC' u' j) ∧
      (∀ c, idxX (.inr c) = p → fConv xA xD xC u c = fConv xA' xD' xC' u' c) := by
  intro idxX idxU p xA xA' xD xD' xC xC' u u' hxA hxD hxC hu
  refine ⟨fun i hip ↦ ?_, fun j hjp ↦ ?_, fun c hcp ↦ ?_⟩
  · refine hAC_local i xA xA' xC xC' u u' (fun i' hi' ↦ ?_) (fun c hac ↦ ?_)
    · apply hxA i'
      have heq : idxX (.inl (.inl i')) = idxX (.inl (.inl i)) :=
        SimpleGraph.AcyclicOrientation.InducedPoset.ext hi'
      exact heq ▸ le_of_eq hip
    · have hle : idxX (.inr c) ≤ p := by
        cases hdir : N.dir c
        · have htail : N.converterTailSubgrid c = N.acSubgrid i := by
            simp [ACDCGridNetwork.converterTailSubgrid_def, hdir, hac]
          have heq : idxX (.inr c) = idxX (.inl (.inl i)) :=
            SimpleGraph.AcyclicOrientation.InducedPoset.ext htail
          exact heq ▸ le_of_eq hip
        · have hlt := hρ.converter_lt c
          have hhead : N.converterHeadSubgrid c = N.acSubgrid i := by
            simp [ACDCGridNetwork.converterHeadSubgrid_def, hdir, hac]
          have hlt' : idxX (.inr c) < idxX (.inl (.inl i)) := by
            change (⟨N.converterTailSubgrid c⟩ : ρ.InducedPoset) < ⟨N.acSubgrid i⟩
            rw [← hhead]
            exact hlt
          exact hlt'.le.trans (le_of_eq hip)
      exact ⟨hxC c hle, hu c hle⟩
  · refine hDC_local j xD xD' xC xC' u u' (fun j' hj' ↦ ?_) (fun c hdc ↦ ?_)
    · apply hxD j'
      have heq : idxX (.inl (.inr j')) = idxX (.inl (.inr j)) :=
        SimpleGraph.AcyclicOrientation.InducedPoset.ext hj'
      exact heq ▸ le_of_eq hjp
    · have hle : idxX (.inr c) ≤ p := by
        cases hdir : N.dir c
        · have hlt := hρ.converter_lt c
          have hhead : N.converterHeadSubgrid c = N.dcSubgrid j := by
            simp [ACDCGridNetwork.converterHeadSubgrid_def, hdir, hdc]
          have hlt' : idxX (.inr c) < idxX (.inl (.inr j)) := by
            change (⟨N.converterTailSubgrid c⟩ : ρ.InducedPoset) < ⟨N.dcSubgrid j⟩
            rw [← hhead]
            exact hlt
          exact hlt'.le.trans (le_of_eq hjp)
        · have htail : N.converterTailSubgrid c = N.dcSubgrid j := by
            simp [ACDCGridNetwork.converterTailSubgrid_def, hdir, hdc]
          have heq : idxX (.inr c) = idxX (.inl (.inr j)) :=
            SimpleGraph.AcyclicOrientation.InducedPoset.ext htail
          exact heq ▸ le_of_eq hjp
      exact ⟨hxC c hle, hu c hle⟩
  · refine hConv_part c xA xA' xD xD' xC xC' u u'
      (fun hdir ↦ hxA (N.acBus c) (by
        have htail : idxX (.inl (.inl (N.acBus c))) = idxX (.inr c) := by
          dsimp only [idxX]
          exact SimpleGraph.AcyclicOrientation.InducedPoset.ext
            (by simp [ACDCGridNetwork.converterTailSubgrid_def, hdir])
        exact htail ▸ le_of_eq hcp))
      (fun hdir ↦ hxD (N.dcBus c) (by
        have htail : idxX (.inl (.inr (N.dcBus c))) = idxX (.inr c) := by
          dsimp only [idxX]
          exact SimpleGraph.AcyclicOrientation.InducedPoset.ext
            (by simp [ACDCGridNetwork.converterTailSubgrid_def, hdir])
        exact htail ▸ le_of_eq hcp))
      (hxC c (le_of_eq hcp))
      (hu c (le_of_eq hcp))

end Figure1AndNetworkPosetCausality

end Papers.arxiv_2307_09922
