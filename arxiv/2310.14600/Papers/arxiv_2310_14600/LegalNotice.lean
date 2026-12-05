module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martha N. Kamkuemah, J. W. Sanders, "NFT
   formalised", arXiv:2310.14600 (v1), https://arxiv.org/abs/2310.14600v1. Original paper
   copyright (c) 2023 Martha N. Kamkuemah, J. W. Sanders, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_14600.Blockchain

import Mathlib.Tactic.NormNum

/-!
# Case Study: Serving Legal Notice via Standard Methods and NFT

This module formalizes Section 5 (`\label{sec.law}`, *"Case study: serving legal notice"*,
lines 809–1069) of Martha N. Kamkuemah and J. W. Sanders, *"NFT formalised"*
(`arXiv:2310.14600v1`):

- The five methods of serving legal notice $nn$ from court $cc \in Pop$ to recipient $rr \in Pop$
  (`ServiceMethod`):
  - ($\alpha$) directly by an officer of the court to the recipient;
  - ($\beta$) by registered post to the recipient;
  - ($\gamma$) by email to the recipient's email address;
  - ($\delta$) by publication in a newspaper's public notices;
  - ($\varepsilon$) by NFT to an e-wallet.
- The four derived epistemic properties of service (Equations (11)–(14), `\label{eq.(a)}` to
  `\label{eq.(d)}`, lines 879–903):
  - Property (`\ref{eq.(a)}`, `ServicePropA`): $K_{rr} \phi_2$ (the recipient $rr$ knows the
    authority of the method of being served notice).
  - Property (`\ref{eq.(b)}`, `ServicePropB`): $K_{cc} \phi_3$ (the court $cc$ knows that $rr$ has
    been served with $nn$).
  - Property (`\ref{eq.(c)}`, `ServicePropC`): $K_{rr} K_{cc} \phi_3$ (the recipient $rr$ knows
    that the court knows $rr$ has been served).
  - Literal vs. repaired Property (`\ref{eq.(d)}`): `ServicePropDLiteral` formalizes Equation (14)
    (`\label{eq.(d)}`, line 902) literally over `x ∈ Pop`, and
    `not_servicePropB_and_servicePropDLiteral` / `exists_s5_servicePropB_not_servicePropDLiteral`
    prove under standard Lean axioms that it conflicts with `ServicePropB` whenever `cc ∈ Pop`,
    `cc ≠ rr`, and `(R cc).IsRefl`. The repaired `ServicePropD` faithfully excludes the court
    itself (`x ∈ Pop → x ≠ cc → ...`) in accordance with the accompanying text ("for others",
    line 896), eliminating any extra population parameter.
- Epistemic deductions and blockchain-backed Theorem 3:
  - `nft_service_achieves_properties` and `nft_service_of_blockchain_trace` explicitly consume
    `SatisfiesNFTSpec` / `blockchain_correctness_thm`, `PC(Pop, φ₀)` (court authority),
    `φ₁ := (notice = nn)`, NFT ownership transfer `cc → rr`, `PC({cc, rr}, φ₃)` (reliability of
    blockchain e-wallet communication between `{cc, rr}`), and third-party uncertainty for
    `x ∈ Pop` with `x ≠ cc` and `x ≠ rr`.
- Non-vacuous multi-world S5 Kripke realizations (`PopAgent`, `Bool × Bool`, actual world
  `(true, true)`):
  - `exists_nft_service_blockchain_witness` realizes method ($\varepsilon$) via an actual
    `BaseAction` blockchain trace where `bystander` knows public NFT ownership while remaining
    uncertain about encrypted notice delivery `φ₃`.
  - `exists_kripke_models_service_table` realizes all five rows ($\alpha, \beta, \gamma, \delta,
    \varepsilon$) of the Section 5 table on S5 frames where the actual world `(true, true)`
    satisfies `φ₀ ∧ φ₂ ∧ φ₃` in every row (including $\delta$).

## Main declarations

- `Papers.arxiv_2310_14600.ServiceMethod`: the five service methods $(\alpha)$–$(\varepsilon)$.
- `Papers.arxiv_2310_14600.ServicePropA`, `Papers.arxiv_2310_14600.ServicePropB`,
  `Papers.arxiv_2310_14600.ServicePropC`, `Papers.arxiv_2310_14600.ServicePropDLiteral`,
  `Papers.arxiv_2310_14600.ServicePropD`, `Papers.arxiv_2310_14600.AchievesAllServiceProps`:
  Equations (11)–(14) (`\label{eq.(a)}` to `\label{eq.(d)}`).
- `Papers.arxiv_2310_14600.not_servicePropB_and_servicePropDLiteral`,
  `Papers.arxiv_2310_14600.exists_s5_servicePropB_not_servicePropDLiteral`: Case-1 disproof of
  the literal unguarded quantifier in `\label{eq.(d)}` (line 902).
- `Papers.arxiv_2310_14600.nft_service_achieves_properties`,
  `Papers.arxiv_2310_14600.nft_service_of_blockchain_trace`: Theorem 3 wired
  to `SatisfiesNFTSpec` and `blockchain_correctness_thm`.
- `Papers.arxiv_2310_14600.exists_nft_service_blockchain_witness`,
  `Papers.arxiv_2310_14600.exists_kripke_models_service_table`: multi-world S5 table models and
  blockchain-backed witness for ($\varepsilon$).

## Source correspondence

- `NFT3.tex` (`\label{sec.law}`, Equations `\label{eq.(a)}` to
  `\label{eq.(d)}`, lines 817–903):
  `ServiceMethod`, `ServicePropA`, `ServicePropB`, `ServicePropC`, `ServicePropDLiteral`,
  `ServicePropD`, `AchievesAllServiceProps`, `not_servicePropB_and_servicePropDLiteral`.
- `NFT3.tex` (Lemma 2 `\label{lem.serve}` and comparison table,
  lines 909–995):
  `servicePropA_of_publiclyCertified_authority`,
  `servicePropB_of_publiclyCertified_service`, `servicePropC_of_publiclyCertified_service`,
  `not_servicePropC_of_not_servicePropB`, `servicePropD_of_third_party_uncertainty`,
  `not_servicePropD_of_third_party_knows`, `ServiceMethod.MatchesTable`,
  `exists_kripke_models_service_table`.
- `NFT3.tex` (Theorem 3 `\label{thm.sln}`, lines 1001–1069):
  `servicePropA_of_publiclyCertified_court_and_nft`, `nft_service_achieves_properties`,
  `nft_service_of_blockchain_trace`, `exists_nft_service_blockchain_witness`.

## Formalization Notes

- Equation (14) (`\label{eq.(d)}`, line 902) omits the restriction `x ≠ cc` on the implicit
  universal quantifier over `x ∈ Pop`, conflicting with Equation (12) (`\label{eq.(b)}`,
  `K_{cc} φ₃`) whenever `cc ∈ Pop`, `cc ≠ rr`, and `(R cc).IsRefl`. Proved via
  `not_servicePropB_and_servicePropDLiteral` and repaired in `ServicePropD` per line 896 ("for
  others"). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2310_14600

universe u v w

variable {Agent : Type u} {Asset : Type v} {W : Type w}

/-! ### Section 5: Service Methods and Properties (11)–(14) -/

/-- The five methods of serving a legal notice considered in Section 5 (`\label{sec.law}`,
lines 819–843):
- `alpha` ($\alpha$): an officer of the court directly to the recipient;
- `beta` ($\beta$): registered post to the recipient;
- `gamma` ($\gamma$): email to the recipient's email address;
- `delta` ($\delta$): publication in a newspaper's public notices;
- `epsilon` ($\varepsilon$): NFT to an e-wallet. -/
inductive ServiceMethod
  /-- Method ($\alpha$): direct service by an officer of the court. -/
  | alpha : ServiceMethod
  /-- Method ($\beta$): service by registered post. -/
  | beta : ServiceMethod
  /-- Method ($\gamma$): service by email. -/
  | gamma : ServiceMethod
  /-- Method ($\delta$): service by newspaper publication. -/
  | delta : ServiceMethod
  /-- Method ($\varepsilon$): service by NFT to an e-wallet. -/
  | epsilon : ServiceMethod
  deriving DecidableEq, Repr

/-- Default service method `ServiceMethod.alpha`. -/
instance : Inhabited ServiceMethod := ⟨.alpha⟩

/-- Property (`\label{eq.(a)}`, Equation (11), Section 5, lines 879–885):
the recipient $rr$ knows the authority $\phi_2$ of the method/officer serving notice,
$K_{rr} \phi_2$. -/
def ServicePropA (R : Agent → SetRel W W) (rr : Agent) (φ₂ : Set W) : Set W :=
  knows R rr φ₂

/-- Definitional expansion of `ServicePropA`. -/
theorem servicePropA_def (R : Agent → SetRel W W) (rr : Agent) (φ₂ : Set W) :
    ServicePropA R rr φ₂ = knows R rr φ₂ := by
  unfold ServicePropA
  rfl

/-- Unfolding characterization of `ServicePropA`. -/
@[simp]
theorem mem_servicePropA_iff {R : Agent → SetRel W W} {rr : Agent} {φ₂ : Set W} {w : W} :
    w ∈ ServicePropA R rr φ₂ ↔ w ∈ knows R rr φ₂ := Iff.rfl

/-- Property (`\label{eq.(b)}`, Equation (12), Section 5, lines 886–890):
the court $cc$ knows that recipient $rr$ has been served with notice $nn$ ($\phi_3$),
$K_{cc} \phi_3$. -/
def ServicePropB (R : Agent → SetRel W W) (cc : Agent) (φ₃ : Set W) : Set W :=
  knows R cc φ₃

/-- Definitional expansion of `ServicePropB`. -/
theorem servicePropB_def (R : Agent → SetRel W W) (cc : Agent) (φ₃ : Set W) :
    ServicePropB R cc φ₃ = knows R cc φ₃ := by
  unfold ServicePropB
  rfl

/-- Unfolding characterization of `ServicePropB`. -/
@[simp]
theorem mem_servicePropB_iff {R : Agent → SetRel W W} {cc : Agent} {φ₃ : Set W} {w : W} :
    w ∈ ServicePropB R cc φ₃ ↔ w ∈ knows R cc φ₃ := Iff.rfl

/-- Property (`\label{eq.(c)}`, Equation (13), Section 5, lines 891–894):
recipient $rr$ knows that the court $cc$ knows $rr$ has been served with notice $nn$,
$K_{rr} K_{cc} \phi_3$. -/
def ServicePropC (R : Agent → SetRel W W) (cc rr : Agent) (φ₃ : Set W) : Set W :=
  knows R rr (knows R cc φ₃)

/-- Definitional expansion of `ServicePropC`. -/
theorem servicePropC_def (R : Agent → SetRel W W) (cc rr : Agent) (φ₃ : Set W) :
    ServicePropC R cc rr φ₃ = knows R rr (knows R cc φ₃) := by
  unfold ServicePropC
  rfl

/-- Unfolding characterization of `ServicePropC`. -/
@[simp]
theorem mem_servicePropC_iff {R : Agent → SetRel W W} {cc rr : Agent} {φ₃ : Set W} {w : W} :
    w ∈ ServicePropC R cc rr φ₃ ↔ w ∈ knows R rr (knows R cc φ₃) := Iff.rfl

/-- Literal reading of Display (14) (`\label{eq.(d)}`, line 902) quantifying `x` over all of
`Pop` without excluding the court `cc`: $K_{cc} (\forall x \in Pop,\, K_x \phi_3 \implies x = rr)$.
-/
def ServicePropDLiteral (R : Agent → SetRel W W) (Pop : Set Agent) (cc rr : Agent)
    (φ₃ : Set W) : Set W :=
  knows R cc {w' : W | ∀ x ∈ Pop, w' ∈ knows R x φ₃ → x = rr}

/-- Definitional expansion of `ServicePropDLiteral`. -/
theorem servicePropDLiteral_def (R : Agent → SetRel W W) (Pop : Set Agent) (cc rr : Agent)
    (φ₃ : Set W) :
    ServicePropDLiteral R Pop cc rr φ₃ =
      knows R cc {w' : W | ∀ x ∈ Pop, w' ∈ knows R x φ₃ → x = rr} := by
  unfold ServicePropDLiteral
  rfl

/-- Unfolding characterization of `ServicePropDLiteral`. -/
@[simp]
theorem mem_servicePropDLiteral_iff {R : Agent → SetRel W W} {Pop : Set Agent} {cc rr : Agent}
    {φ₃ : Set W} {w : W} :
    w ∈ ServicePropDLiteral R Pop cc rr φ₃ ↔
      ∀ w' : W, (w, w') ∈ R cc → ∀ x ∈ Pop, w' ∈ knows R x φ₃ → x = rr := by
  unfold ServicePropDLiteral
  rw [mem_knows_iff]
  rfl

/-- Case-1 Disproof of the literal unguarded reading of `\label{eq.(d)}` (line 902):
whenever `cc ∈ Pop`, `cc ≠ rr`, and court knowledge `K_{cc}` satisfies the truth axiom
`[(R cc).IsRefl]`, Property (`\ref{eq.(b)}`) ($K_{cc} \phi_3$) and `ServicePropDLiteral`
($K_{cc}(\forall x \in Pop,\, K_x \phi_3 \implies x = rr)$) are jointly unsatisfiable. -/
theorem not_servicePropB_and_servicePropDLiteral {R : Agent → SetRel W W}
    {Pop : Set Agent} {cc rr : Agent} [(R cc).IsRefl] (hcc : cc ∈ Pop) (hne : cc ≠ rr)
    {φ₃ : Set W} {w : W} :
    ¬ (w ∈ ServicePropB R cc φ₃ ∧ w ∈ ServicePropDLiteral R Pop cc rr φ₃) := by
  rintro ⟨hB, hD⟩
  exact hne (mem_servicePropDLiteral_iff.mp hD w ((R cc).refl w) cc hcc
    (mem_servicePropB_iff.mp hB))

/-- Repaired Property (`\label{eq.(d)}`, Equation (14), Section 5, lines 895–903):
the court $cc$ knows that notice $nn$ has been served privately to $rr$ among non-court members
of `Pop` ("The only way for others to know about $nn$ is by $rr$ telling them. So ruling out $rr$'s
private communications after receiving $nn$, $K_{cc}((K_x \phi_3) \implies x = rr)$" for other
agents $x \in Pop \setminus \{cc\}$). -/
def ServicePropD (R : Agent → SetRel W W) (Pop : Set Agent) (cc rr : Agent)
    (φ₃ : Set W) : Set W :=
  knows R cc {w' : W | ∀ x ∈ Pop, x ≠ cc → w' ∈ knows R x φ₃ → x = rr}

/-- Definitional expansion of `ServicePropD`. -/
theorem servicePropD_def (R : Agent → SetRel W W) (Pop : Set Agent) (cc rr : Agent)
    (φ₃ : Set W) :
    ServicePropD R Pop cc rr φ₃ =
      knows R cc {w' : W | ∀ x ∈ Pop, x ≠ cc → w' ∈ knows R x φ₃ → x = rr} := by
  unfold ServicePropD
  rfl

/-- Unfolding characterization of `ServicePropD`. -/
@[simp]
theorem mem_servicePropD_iff {R : Agent → SetRel W W} {Pop : Set Agent} {cc rr : Agent}
    {φ₃ : Set W} {w : W} :
    w ∈ ServicePropD R Pop cc rr φ₃ ↔
      ∀ w' : W, (w, w') ∈ R cc → ∀ x ∈ Pop, x ≠ cc → w' ∈ knows R x φ₃ → x = rr := by
  unfold ServicePropD
  rw [mem_knows_iff]
  rfl

/-- Conjunction of all four service properties (`\label{eq.(a)}` to `\label{eq.(d)}`) at world $w$.
-/
def AchievesAllServiceProps (R : Agent → SetRel W W) (Pop : Set Agent) (cc rr : Agent)
    (φ₂ φ₃ : Set W) (w : W) : Prop :=
  w ∈ ServicePropA R rr φ₂ ∧
    w ∈ ServicePropB R cc φ₃ ∧
    w ∈ ServicePropC R cc rr φ₃ ∧
    w ∈ ServicePropD R Pop cc rr φ₃

/-- Definitional expansion of `AchievesAllServiceProps`. -/
theorem achievesAllServiceProps_def (R : Agent → SetRel W W) (Pop : Set Agent)
    (cc rr : Agent) (φ₂ φ₃ : Set W) (w : W) :
    AchievesAllServiceProps R Pop cc rr φ₂ φ₃ w =
      (w ∈ ServicePropA R rr φ₂ ∧
        w ∈ ServicePropB R cc φ₃ ∧
        w ∈ ServicePropC R cc rr φ₃ ∧
        w ∈ ServicePropD R Pop cc rr φ₃) := by
  unfold AchievesAllServiceProps
  rfl

/-- Unfolding characterization of `AchievesAllServiceProps`. -/
@[simp]
theorem achievesAllServiceProps_iff {R : Agent → SetRel W W} {Pop : Set Agent}
    {cc rr : Agent} {φ₂ φ₃ : Set W} {w : W} :
    AchievesAllServiceProps R Pop cc rr φ₂ φ₃ w ↔
      w ∈ ServicePropA R rr φ₂ ∧
        w ∈ ServicePropB R cc φ₃ ∧
        w ∈ ServicePropC R cc rr φ₃ ∧
        w ∈ ServicePropD R Pop cc rr φ₃ := Iff.rfl

/-! ### Epistemic Deductions for Lemma 2 and Theorem 3 -/

/-- Lemma 2 ($\alpha, \beta$) deduction for Property (`\ref{eq.(a)}`, lines 936–944, 958–961):
if the authority $\phi_2$ of the serving officer or registered-post system is publicly certified
amongst a set of agents $A$ containing recipient $rr$, then $rr$ knows $\phi_2$
(`w ∈ ServicePropA R rr φ₂`). -/
theorem servicePropA_of_publiclyCertified_authority {R : Agent → SetRel W W} [∀ x, (R x).IsRefl]
    {A : Set Agent} {rr : Agent} (hrr : rr ∈ A) {φ₂ : Set W} {w : W}
    (hPC : w ∈ publiclyCertified R A φ₂) :
    w ∈ ServicePropA R rr φ₂ :=
  mem_knows_of_mem_publiclyCertified hPC hrr

/-- Theorem 3 ($\varepsilon$) deduction for Property (`\ref{eq.(a)}`, lines 865–874, 1010–1015):
if court authority $\phi_0$ is publicly certified amongst $Pop$ ($PC(Pop, \phi_0)$), the NFT
system satisfies Specification $\mathcal{N}$ (`SatisfiesNFTSpec`), the court `cc` owns notice asset
`nnAsset` at `t₀` before transferring it to e-wallet `rr` at `t₁`, recipient `rr` knows
$\phi_1 := (\text{notice} = nn)$, and $\phi_0 \cap \{w' \mid Owns(cc, nnAsset, t_0) \land
Owns(rr, nnAsset, t_1)\} \cap \phi_1 \subseteq \phi_2$, then Property (`\ref{eq.(a)}`)
($K_{rr} \phi_2$) holds. -/
theorem servicePropA_of_publiclyCertified_court_and_nft
    {R : Agent → SetRel W W} [∀ x, (R x).IsRefl]
    {Pop : Set Agent} {cc rr : Agent} (hrr : rr ∈ Pop)
    {existingAssets : W → ℕ → Set Asset} {owns : W → Agent → Asset → ℕ → Bool}
    {τ : Agent × Asset × ℕ × Bool → Bitstring}
    (nnAsset : Asset) (t₀ t₁ : ℕ)
    {Notice : Type*} (notice : W → Notice) (nn : Notice)
    {φ₀ φ₂ : Set W} {w : W}
    (hSpec : SatisfiesNFTSpec R existingAssets owns τ w)
    (hOwn₀ : owns w cc nnAsset t₀ = true)
    (hOwn₁ : owns w rr nnAsset t₁ = true)
    (hPC₀ : w ∈ publiclyCertified R Pop φ₀)
    (hKNotice : w ∈ knows R rr {w' : W | notice w' = nn})
    (hEntails : φ₀ ∩ {w' : W | owns w' cc nnAsset t₀ = true ∧ owns w' rr nnAsset t₁ = true} ∩
      {w' : W | notice w' = nn} ⊆ φ₂) :
    w ∈ ServicePropA R rr φ₂ := by
  have hK₀ : w ∈ knows R rr φ₀ := mem_knows_of_mem_publiclyCertified hPC₀ hrr
  have hPCOwn₀ : w ∈ publiclyCertified R Set.univ
      {w' : W | owns w' cc nnAsset t₀ = owns w cc nnAsset t₀} :=
    mem_publiclyCertified_owns_of_satisfiesNFTSpec hSpec cc nnAsset t₀
  have hPCOwn₁ : w ∈ publiclyCertified R Set.univ
      {w' : W | owns w' rr nnAsset t₁ = owns w rr nnAsset t₁} :=
    mem_publiclyCertified_owns_of_satisfiesNFTSpec hSpec rr nnAsset t₁
  have hKOwn₀ : w ∈ knows R rr {w' : W | owns w' cc nnAsset t₀ = true} := by
    have h := mem_knows_of_mem_publiclyCertified hPCOwn₀ (Set.mem_univ rr)
    simpa only [hOwn₀] using h
  have hKOwn₁ : w ∈ knows R rr {w' : W | owns w' rr nnAsset t₁ = true} := by
    have h := mem_knows_of_mem_publiclyCertified hPCOwn₁ (Set.mem_univ rr)
    simpa only [hOwn₁] using h
  have hKOwn : w ∈ knows R rr
      {w' : W | owns w' cc nnAsset t₀ = true ∧ owns w' rr nnAsset t₁ = true} := by
    have hInter : w ∈ knows R rr
        ({w' : W | owns w' cc nnAsset t₀ = true} ∩
          {w' : W | owns w' rr nnAsset t₁ = true}) := by
      rw [knows_inter]
      exact ⟨hKOwn₀, hKOwn₁⟩
    exact hInter
  have hAll : w ∈ knows R rr
      (φ₀ ∩ {w' : W | owns w' cc nnAsset t₀ = true ∧ owns w' rr nnAsset t₁ = true} ∩
        {w' : W | notice w' = nn}) := by
    rw [knows_inter, knows_inter]
    exact ⟨⟨hK₀, hKOwn⟩, hKNotice⟩
  exact knows_mono hEntails hAll

/-- Lemma 2 ($\alpha, \beta$) and Theorem 3 ($\varepsilon$) deduction for Property (`\ref{eq.(b)}`,
lines 950–952, 966–968, 1024–1028): if service of notice $\phi_3$ is publicly certified amongst a
set $A$ containing court $cc$ (in particular $A = \{cc, rr\}$), then $cc$ knows $\phi_3$
(`w ∈ ServicePropB R cc φ₃`). -/
theorem servicePropB_of_publiclyCertified_service {R : Agent → SetRel W W} [∀ x, (R x).IsRefl]
    {A : Set Agent} {cc : Agent} (hcc : cc ∈ A) {φ₃ : Set W} {w : W}
    (hPC₃ : w ∈ publiclyCertified R A φ₃) :
    w ∈ ServicePropB R cc φ₃ :=
  mem_knows_of_mem_publiclyCertified hPC₃ hcc

/-- Lemma 2 ($\alpha, \beta$) and Theorem 3 ($\varepsilon$) deduction for Property (`\ref{eq.(c)}`,
lines 952–954, 966–968, 1053–1056): if service of notice $\phi_3$ is publicly certified amongst a
set $A$ containing both court $cc$ and recipient $rr$ (in particular $A = \{cc, rr\}$), then $rr$
knows that $cc$ knows $\phi_3$ (`w ∈ ServicePropC R cc rr φ₃`). -/
theorem servicePropC_of_publiclyCertified_service {R : Agent → SetRel W W}
    {A : Set Agent} {cc rr : Agent} (hcc : cc ∈ A) (hrr : rr ∈ A) {φ₃ : Set W} {w : W}
    (hPC₃ : w ∈ publiclyCertified R A φ₃) :
    w ∈ ServicePropC R cc rr φ₃ := by
  rw [mem_servicePropC_iff]
  rw [mem_publiclyCertified_iff] at hPC₃
  exact hPC₃ rr hrr cc hcc

/-- Lemma 2 ($\gamma$) deduction for failure of Property (`\ref{eq.(c)}`) from failure of Property
(`\ref{eq.(b)}`, Section 5, lines 982–985: "Property (\ref{eq.(b)}) fails because of communication
delays and failures. Since all users know that, the second-order (\ref{eq.(c)}) also fails"):
by veridicality of $K_{rr}$ (`[(R rr).IsRefl]`), if $w \notin K_{cc} \phi_3$, then
$w \notin K_{rr} K_{cc} \phi_3$. -/
theorem not_servicePropC_of_not_servicePropB {R : Agent → SetRel W W}
    {cc rr : Agent} [(R rr).IsRefl] {φ₃ : Set W} {w : W}
    (hNotB : w ∉ ServicePropB R cc φ₃) :
    w ∉ ServicePropC R cc rr φ₃ :=
  fun hC ↦ hNotB (mem_of_mem_knows hC)

/-- Lemma 2 ($\alpha, \beta, \gamma$) and Theorem 3 ($\varepsilon$) deduction for Property
(`\ref{eq.(d)}`, lines 954–955, 969–970, 974–981, 1056–1060):
if at every world $w'$ epistemically accessible to court $cc$ from $w$, every other population
member $x \in Pop$ with $x \ne cc$ and $x \ne rr$ has at least one epistemic alternative
$w'' \in (R x).\mathrm{succ}(w')$ in which $\phi_3$ does not hold (because delivery is
private/encrypted to $rr$ and $rr$ has not communicated $nn$ to others), then repaired
`ServicePropD R Pop cc rr φ₃` holds at $w$. -/
theorem servicePropD_of_third_party_uncertainty {R : Agent → SetRel W W}
    {Pop : Set Agent} {cc rr : Agent} {φ₃ : Set W} {w : W}
    (hPrivate : ∀ w' : W, (w, w') ∈ R cc →
      ∀ x ∈ Pop, x ≠ cc → x ≠ rr → ∃ w'' : W, (w', w'') ∈ R x ∧ w'' ∉ φ₃) :
    w ∈ ServicePropD R Pop cc rr φ₃ := by
  rw [mem_servicePropD_iff]
  intro w' hww' x hxPop hneCc hKx
  by_contra hneRr
  obtain ⟨w'', hw'w'', hNotφ₃⟩ := hPrivate w' hww' x hxPop hneCc hneRr
  exact hNotφ₃ (mem_knows_iff.mp hKx w'' hw'w'')

/-- Lemma 2 ($\delta$) refutation of Property (`\ref{eq.(d)}`) under public notice (lines 988–994):
if at some world $w'$ accessible to court $cc$ from $w$, a third party $x \in Pop$ distinct from
both `cc` and `rr` knows $\phi_3$, then Property (`\ref{eq.(d)}`) fails at $w$. -/
theorem not_servicePropD_of_third_party_knows {R : Agent → SetRel W W}
    {Pop : Set Agent} {cc rr : Agent} {φ₃ : Set W} {w w' : W}
    (hww' : (w, w') ∈ R cc) {x : Agent} (hxPop : x ∈ Pop) (hneCc : x ≠ cc) (hneRr : x ≠ rr)
    (hKx : w' ∈ knows R x φ₃) :
    w ∉ ServicePropD R Pop cc rr φ₃ :=
  fun hD ↦ hneRr (mem_servicePropD_iff.mp hD w' hww' x hxPop hneCc hKx)

/-- Theorem 3 (`\label{thm.sln}`, Service by NFT, Section 5, lines 1001–1061):
Method $\varepsilon$, serving legal notice $nn$ by NFT from court $cc \in Pop$ to e-wallet
$rr \in Pop$, achieves all four Properties (`\ref{eq.(a)}`) to (`\ref{eq.(d)}`):
1. Property (`\ref{eq.(a)}`) holds from `PC(Pop, φ₀)`, Specification $\mathcal{N}$
   (`SatisfiesNFTSpec`), NFT ownership `cc → rr` of `nnAsset`, and `rr`'s knowledge of
   `φ₁ := (notice = nn)` (lines 1010–1015).
2. Properties (`\ref{eq.(b)}`) and (`\ref{eq.(c)}`) hold from $PC(\{cc, rr\}, \phi_3)$ (reliable
   encrypted e-wallet communication between `{cc, rr}` via the blockchain network $Net$, without
   leaking $\phi_3$ to bystanders $x \notin \{cc, rr\}$, lines 1017–1056).
3. Repaired Property (`\ref{eq.(d)}`) holds because non-court third parties $x \in Pop$ outside
   the e-wallet $rr$ ($x \ne cc, x \ne rr$) retain epistemic uncertainty about $\phi_3$
   (lines 1056–1060). -/
theorem nft_service_achieves_properties {R : Agent → SetRel W W} [∀ x, (R x).IsRefl]
    {Pop : Set Agent} {cc rr : Agent} (hrr : rr ∈ Pop)
    {existingAssets : W → ℕ → Set Asset} {owns : W → Agent → Asset → ℕ → Bool}
    {τ : Agent × Asset × ℕ × Bool → Bitstring}
    (nnAsset : Asset) (t₀ t₁ : ℕ)
    {Notice : Type*} (notice : W → Notice) (nn : Notice)
    {φ₀ φ₂ φ₃ : Set W} {w : W}
    (hSpec : SatisfiesNFTSpec R existingAssets owns τ w)
    (hOwn₀ : owns w cc nnAsset t₀ = true)
    (hOwn₁ : owns w rr nnAsset t₁ = true)
    (hPC₀ : w ∈ publiclyCertified R Pop φ₀)
    (hPC₃ : w ∈ publiclyCertified R ({cc, rr} : Set Agent) φ₃)
    (hKNotice : w ∈ knows R rr {w' : W | notice w' = nn})
    (hEntails : φ₀ ∩ {w' : W | owns w' cc nnAsset t₀ = true ∧ owns w' rr nnAsset t₁ = true} ∩
      {w' : W | notice w' = nn} ⊆ φ₂)
    (hPrivate : ∀ w' : W, (w, w') ∈ R cc →
      ∀ x ∈ Pop, x ≠ cc → x ≠ rr → ∃ w'' : W, (w', w'') ∈ R x ∧ w'' ∉ φ₃) :
    AchievesAllServiceProps R Pop cc rr φ₂ φ₃ w :=
  achievesAllServiceProps_iff.mpr
    ⟨servicePropA_of_publiclyCertified_court_and_nft hrr nnAsset t₀ t₁ notice nn hSpec hOwn₀
        hOwn₁ hPC₀ hKNotice hEntails,
      servicePropB_of_publiclyCertified_service (Set.mem_insert cc {rr}) hPC₃,
      servicePropC_of_publiclyCertified_service (Set.mem_insert cc {rr})
        (Set.mem_insert_of_mem cc (Set.mem_singleton rr)) hPC₃,
      servicePropD_of_third_party_uncertainty hPrivate⟩

/-- Full Theorem 3 integration directly over a `BaseAction` blockchain trace
satisfying Theorem 1 (`\label{thm.corr}`, `blockchain_correctness_thm`): connects blockchain state
public certifiability `hPCbc` and e-wallet trust extension `hWallet` directly to
`AchievesAllServiceProps` for legal-notice service via NFT. -/
theorem nft_service_of_blockchain_trace [DecidableEq Agent] [DecidableEq Asset]
    {R : Agent → SetRel W W} [∀ x, (R x).IsRefl] [∀ x, (R x).IsTrans]
    {Net Pop : Set Agent} {cc rr : Agent} (hrr : rr ∈ Pop)
    {τ : Agent × Asset × ℕ × Bool → Bitstring} (hτ : Function.Injective τ)
    (actions : W → ℕ → BaseAction Agent Asset)
    (hPCbc : ∀ (t : ℕ) (w' : W),
      w' ∈ publiclyCertifiedVal R Net (fun w'' ↦ traceBaseBlockchain τ (actions w'') t))
    (hWallet : ∀ (a : Agent) (α : Asset) (t : ℕ) (x : Agent) (w' : W),
      ∃ vx ∈ Net,
        w' ∈ knows R x
          (publiclyCertifiedVal R Net
            (fun w'' ↦ τ (a, α, t, bcOwnsBool (traceBaseBlockchain τ (actions w'') t) a α))) ∧
        ∀ u ∈ Net,
          w' ∈ knows R u
            (knowsVal R x
              (fun w'' ↦ τ (a, α, t, bcOwnsBool (traceBaseBlockchain τ (actions w'') t) a α))))
    (nnAsset : Asset) (t₀ t₁ : ℕ)
    {Notice : Type*} (notice : W → Notice) (nn : Notice)
    {φ₀ φ₂ φ₃ : Set W} {w : W}
    (hOwn₀ : bcOwns (traceBaseBlockchain τ (actions w) t₀) cc nnAsset)
    (hOwn₁ : bcOwns (traceBaseBlockchain τ (actions w) t₁) rr nnAsset)
    (hPC₀ : w ∈ publiclyCertified R Pop φ₀)
    (hPC₃ : w ∈ publiclyCertified R ({cc, rr} : Set Agent) φ₃)
    (hKNotice : w ∈ knows R rr {w' : W | notice w' = nn})
    (hEntails : φ₀ ∩
      {w' : W | bcOwnsBool (traceBaseBlockchain τ (actions w') t₀) cc nnAsset = true ∧
        bcOwnsBool (traceBaseBlockchain τ (actions w') t₁) rr nnAsset = true} ∩
      {w' : W | notice w' = nn} ⊆ φ₂)
    (hPrivate : ∀ w' : W, (w, w') ∈ R cc →
      ∀ x ∈ Pop, x ≠ cc → x ≠ rr → ∃ w'' : W, (w', w'') ∈ R x ∧ w'' ∉ φ₃) :
    AchievesAllServiceProps R Pop cc rr φ₂ φ₃ w := by
  have hSpec : SatisfiesNFTSpec R
      (fun w' t ↦ bcExistingAssets (traceBaseBlockchain τ (actions w') t))
      (fun w' a α t ↦ bcOwnsBool (traceBaseBlockchain τ (actions w') t) a α) τ w :=
    blockchain_correctness_thm hτ actions hPCbc hWallet w
  exact nft_service_achieves_properties hrr nnAsset t₀ t₁ notice nn hSpec
    (bcOwnsBool_eq_true_iff.mpr hOwn₀) (bcOwnsBool_eq_true_iff.mpr hOwn₁)
    hPC₀ hPC₃ hKNotice hEntails hPrivate

/-! ### Multi-World S5 Population Models, Erratum Witness, and Section 5 Table Realization -/

/-- Three-agent population carrier for the Section 5 legal-notice models:
the court `cc`, the recipient `rr`, and a third-party member `bystander` of `Pop`. -/
inductive PopAgent
  /-- The court $cc$. -/
  | cc : PopAgent
  /-- The recipient $rr$ of the legal notice. -/
  | rr : PopAgent
  /-- A third-party population member $x \notin \{cc, rr\}$. -/
  | bystander : PopAgent
  deriving DecidableEq, Repr

/-- Default population agent `PopAgent.cc`. -/
instance : Inhabited PopAgent := ⟨.cc⟩

/-- Explicit S5 Kripke counterexample witnessing that `ServicePropB` and `ServicePropDLiteral`
(literal `\label{eq.(d)}`, line 902) cannot jointly hold on `PopAgent`, while `ServicePropB` and
repaired `ServicePropD` hold simultaneously at actual world `(true, true)`. -/
theorem exists_s5_servicePropB_not_servicePropDLiteral :
    ∃ (R : PopAgent → SetRel (Bool × Bool) (Bool × Bool))
      (_ : ∀ a, (R a).IsRefl) (_ : ∀ a, (R a).IsSymm) (_ : ∀ a, (R a).IsTrans)
      (φ₃ : Set (Bool × Bool)),
      (true, true) ∈ ServicePropB R .cc φ₃ ∧
      (true, true) ∉ ServicePropDLiteral R Set.univ .cc .rr φ₃ ∧
      (true, true) ∈ ServicePropD R Set.univ .cc .rr φ₃ := by
  let R : PopAgent → SetRel (Bool × Bool) (Bool × Bool) := fun a ↦
    match a with
    | .cc | .rr => {p | p.1 = p.2}
    | .bystander => {p | p.1.1 = p.2.1}
  have hRefl : ∀ a, (R a).IsRefl := fun a ↦ ⟨fun w ↦ by cases a <;> rfl⟩
  have hSymm : ∀ a, (R a).IsSymm := fun a ↦ ⟨fun _ _ h ↦ by cases a <;> exact h.symm⟩
  have hTrans : ∀ a, (R a).IsTrans := fun a ↦ ⟨fun _ _ _ h1 h2 ↦ by cases a <;> exact h1.trans h2⟩
  let φ₃ : Set (Bool × Bool) := {w | w.2 = true}
  have hB : (true, true) ∈ ServicePropB R .cc φ₃ :=
    mem_servicePropB_iff.mpr (mem_knows_iff.mpr fun w hw ↦ by
      have hEq : ((true, true) : Bool × Bool) = w := hw
      rw [← hEq]
      rfl)
  have hNotDLit : (true, true) ∉ ServicePropDLiteral R Set.univ .cc .rr φ₃ :=
    fun hLit ↦ not_servicePropB_and_servicePropDLiteral
      (Set.mem_univ PopAgent.cc) (by decide) ⟨hB, hLit⟩
  have hD : (true, true) ∈ ServicePropD R Set.univ .cc .rr φ₃ := by
    apply servicePropD_of_third_party_uncertainty
    intro w' hww' x _ hneCc hneRr
    cases x with
    | cc => exact False.elim (hneCc rfl)
    | rr => exact False.elim (hneRr rfl)
    | bystander =>
      exact ⟨(w'.1, false), rfl, by simp [φ₃]⟩
  exact ⟨R, hRefl, hSymm, hTrans, φ₃, hB, hNotDLit, hD⟩

/-- Specification of the Section 5 comparison table (lines 921–930) for each `ServiceMethod` over
`Pop = Set.univ`:
- Methods $\alpha$, $\beta$, and $\varepsilon$ achieve (`\ref{eq.(a)}`), (`\ref{eq.(b)}`),
  (`\ref{eq.(c)}`), and repaired (`\ref{eq.(d)}`).
- Method $\gamma$ (email) achieves (`\ref{eq.(a)}`) and repaired (`\ref{eq.(d)}`), while
  (`\ref{eq.(b)}`) and (`\ref{eq.(c)}`) fail.
- Method $\delta$ (newspaper publication) achieves none of (`\ref{eq.(a)}`) to (`\ref{eq.(d)}`). -/
def ServiceMethod.MatchesTable (m : ServiceMethod) (R : PopAgent → SetRel W W)
    (φ₂ φ₃ : Set W) (w : W) : Prop :=
  match m with
  | .alpha | .beta | .epsilon =>
    AchievesAllServiceProps R Set.univ .cc .rr φ₂ φ₃ w
  | .gamma =>
    w ∈ ServicePropA R .rr φ₂ ∧
      w ∉ ServicePropB R .cc φ₃ ∧
      w ∉ ServicePropC R .cc .rr φ₃ ∧
      w ∈ ServicePropD R Set.univ .cc .rr φ₃
  | .delta =>
    w ∉ ServicePropA R .rr φ₂ ∧
      w ∉ ServicePropB R .cc φ₃ ∧
      w ∉ ServicePropC R .cc .rr φ₃ ∧
      w ∉ ServicePropD R Set.univ .cc .rr φ₃

private def popBitEncode (p : PopAgent × Fin 2 × ℕ × Bool) : Bitstring :=
  let aBits : List Bool :=
    match p.1 with
    | .cc => [false, false]
    | .rr => [true, false]
    | .bystander => [false, true]
  aBits ++ [decide (p.2.1 = 1), p.2.2.2] ++ List.replicate p.2.2.1 true

private theorem popFin2EqOfBit {α α' : Fin 2}
    (h : decide (α = 1) = decide (α' = 1)) : α = α' := by
  revert α α' h
  decide

private theorem popBitEncode_injective : Function.Injective popBitEncode := by
  intro p q h
  rcases p with ⟨a, α, t, b⟩
  rcases q with ⟨a', α', t', b'⟩
  have ha : a = a' := by
    cases a <;> cases a' <;> simp [popBitEncode] at h <;> rfl
  subst ha
  cases a <;> dsimp [popBitEncode] at h
  all_goals
    injection h with _ h1
    injection h1 with _ h2
    injection h2 with hα h3
    injection h3 with hb hRep
    have hα' : α = α' := popFin2EqOfBit hα
    have ht' : t = t' := by simpa using congrArg List.length hRep
    subst hα' hb ht'
    rfl

/-- Concrete blockchain-backed non-vacuity witness for Theorem 3 (`\label{thm.sln}`, Method
$\varepsilon$): over `PopAgent`, `W = Bool × Bool`, and `Fin 2`, executes a real `BaseAction`
sequence (`deposit .rr 5 → mint .cc 0 → txO .cc .rr 0 2`) in the actual world `(true, true)`,
applying `nft_service_of_blockchain_trace` to prove all four properties (`\ref{eq.(a)}`)–
(`\ref{eq.(d)}`) while `bystander` genuinely observes public on-chain NFT ownership yet cannot
learn the encrypted private service proposition `φ₃`. -/
theorem exists_nft_service_blockchain_witness :
    ∃ (R : PopAgent → SetRel (Bool × Bool) (Bool × Bool))
      (_ : ∀ a, (R a).IsRefl) (_ : ∀ a, (R a).IsSymm) (_ : ∀ a, (R a).IsTrans)
      (τ : PopAgent × Fin 2 × ℕ × Bool → Bitstring)
      (actions : Bool × Bool → ℕ → BaseAction PopAgent (Fin 2))
      (φ₀ φ₂ φ₃ : Set (Bool × Bool)),
      Function.Injective τ ∧
      (true, true) ∈ φ₀ ∧ (true, true) ∈ φ₂ ∧ (true, true) ∈ φ₃ ∧
      (true, true) ∈ publiclyCertified R Set.univ φ₀ ∧
      AchievesAllServiceProps R Set.univ .cc .rr φ₂ φ₃ (true, true) ∧
      (true, true) ∈ knows R .bystander
        {w' : Bool × Bool |
          bcOwnsBool (traceBaseBlockchain τ (actions w') 3) .rr 0 = true} ∧
      (true, true) ∉ knows R .bystander φ₃ := by
  let R : PopAgent → SetRel (Bool × Bool) (Bool × Bool) := fun a ↦
    match a with
    | .cc | .rr => {p | p.1 = p.2}
    | .bystander => {p | p.1.1 = p.2.1}
  have hRefl : ∀ a, (R a).IsRefl := fun a ↦ ⟨fun w ↦ by cases a <;> rfl⟩
  have hSymm : ∀ a, (R a).IsSymm := fun a ↦ ⟨fun _ _ h ↦ by cases a <;> exact h.symm⟩
  have hTrans : ∀ a, (R a).IsTrans := fun a ↦ ⟨fun _ _ _ h1 h2 ↦ by cases a <;> exact h1.trans h2⟩
  let actions : Bool × Bool → ℕ → BaseAction PopAgent (Fin 2) := fun w t ↦
    if w.1 then
      match t with
      | 0 => .deposit .rr 5
      | 1 => .mint .cc 0
      | 2 => .txO .cc .rr 0 2
      | _ => .deposit .cc 0
    else
      match t with
      | 0 => .mint .bystander 1
      | _ => .deposit .cc 0
  have hActFst : ∀ w w' : Bool × Bool, w.1 = w'.1 → actions w = actions w' := by
    intro w w' h
    funext t
    simp [actions, h]
  have hTraceFst : ∀ (t : ℕ) (w w' : Bool × Bool), w.1 = w'.1 →
      traceBaseBlockchain popBitEncode (actions w) t =
        traceBaseBlockchain popBitEncode (actions w') t := by
    intro t w w' h
    rw [hActFst w w' h]
  have hRFst : ∀ (a : PopAgent) (w w' : Bool × Bool), (w, w') ∈ R a → w.1 = w'.1 := by
    intro a w w' h
    cases a
    · exact congrArg Prod.fst h
    · exact congrArg Prod.fst h
    · exact h
  let Net : Set PopAgent := {.cc}
  have hPCbc : ∀ (t : ℕ) (w' : Bool × Bool),
      w' ∈ publiclyCertifiedVal R Net
        (fun w'' ↦ traceBaseBlockchain popBitEncode (actions w'') t) := by
    intro t w'
    rw [mem_publiclyCertifiedVal_iff]
    intro x _ y _
    rw [mem_knows_iff]
    intro w₁ _
    rw [mem_knowsVal_iff]
    refine ⟨traceBaseBlockchain popBitEncode (actions w₁) t, fun w₂ hw₂ ↦ ?_⟩
    exact hTraceFst t w₂ w₁ (hRFst y w₁ w₂ hw₂).symm
  have hWallet : ∀ (a : PopAgent) (α : Fin 2) (t : ℕ) (x : PopAgent) (w' : Bool × Bool),
      ∃ vx ∈ Net,
        w' ∈ knows R x
          (publiclyCertifiedVal R Net
            (fun w'' ↦ popBitEncode
              (a, α, t, bcOwnsBool (traceBaseBlockchain popBitEncode (actions w'') t) a α))) ∧
        ∀ u ∈ Net,
          w' ∈ knows R u
            (knowsVal R x
              (fun w'' ↦ popBitEncode
                (a, α, t, bcOwnsBool (traceBaseBlockchain popBitEncode (actions w'') t) a α))) := by
    intro a α t x w'
    refine ⟨PopAgent.cc, Set.mem_singleton PopAgent.cc, mem_knows_iff.mpr fun w₁ _ ↦
        mem_publiclyCertifiedVal_iff.mpr fun u _ v _ ↦
        mem_knows_iff.mpr fun w₂ _ ↦ mem_knowsVal_iff.mpr ?_,
      fun u _ ↦ mem_knows_iff.mpr fun w₁ _ ↦ mem_knowsVal_iff.mpr ?_⟩
    · refine ⟨popBitEncode
          (a, α, t, bcOwnsBool (traceBaseBlockchain popBitEncode (actions w₂) t) a α),
        fun w₃ hw₃ ↦ ?_⟩
      exact congrArg (fun c ↦ popBitEncode (a, α, t, bcOwnsBool c a α))
        (hTraceFst t w₃ w₂ (hRFst v w₂ w₃ hw₃).symm)
    · refine ⟨popBitEncode
          (a, α, t, bcOwnsBool (traceBaseBlockchain popBitEncode (actions w₁) t) a α),
        fun w₂ hw₂ ↦ ?_⟩
      exact congrArg (fun c ↦ popBitEncode (a, α, t, bcOwnsBool c a α))
        (hTraceFst t w₂ w₁ (hRFst x w₁ w₂ hw₂).symm)
  -- Trace evaluation at (true, true)
  have ht0 : traceBaseBlockchain popBitEncode (actions (true, true)) 0 = [] :=
    traceBaseBlockchain_zero _ _
  have hAct0 : actions (true, true) 0 = .deposit .rr 5 := rfl
  have hAct1 : actions (true, true) 1 = .mint .cc 0 := rfl
  have hAct2 : actions (true, true) 2 = .txO .cc .rr 0 2 := rfl
  have ht1 : traceBaseBlockchain popBitEncode (actions (true, true)) 1 =
      appendBlock (Block.deposit .rr 5 1) [] := by
    rw [traceBaseBlockchain_succ, ht0, hAct0, BaseAction.toAction_deposit,
      stepBlockchain_deposit]
    exact depositOp_of_nonneg [] PopAgent.rr (amount := 5) 0 (by norm_num)
  have hMintPre1 : mintPrecond (traceBaseBlockchain popBitEncode (actions (true, true)) 1) 0 := by
    rw [mintPrecond_def, ht1, appendBlock_def, bcOwnerHistory_def]
    simp
  have ht2 : traceBaseBlockchain popBitEncode (actions (true, true)) 2 =
      appendBlock (Block.mint (mkOwnershipToken popBitEncode .cc 0 2))
        (traceBaseBlockchain popBitEncode (actions (true, true)) 1) := by
    rw [traceBaseBlockchain_succ, hAct1, BaseAction.toAction_mint, stepBlockchain_mint]
    exact mintOp_of_precond popBitEncode PopAgent.cc 1 hMintPre1
  have hOwn2 : bcOwns (traceBaseBlockchain popBitEncode (actions (true, true)) 2) .cc 0 := by
    rw [ht2, appendBlock_def, bcOwns_iff, bcOwnerHistory_append, ht1, appendBlock_def,
      bcOwnerHistory_def]
    simp [bcOwnerHistory_def]
  have hBal2 : bcBalance (traceBaseBlockchain popBitEncode (actions (true, true)) 2) .rr = 5 := by
    rw [ht2, appendBlock_def, bcBalance_append, ht1, appendBlock_def, bcBalance_def,
      bcSales_def, bcPurchases_def]
    simp [bcBalance_def, bcSales_def, bcPurchases_def]
  have hTxOPre2 : txOPrecond (traceBaseBlockchain popBitEncode (actions (true, true)) 2)
      .cc .rr 0 2 := txOPrecond_iff.mpr ⟨hOwn2, by rw [hBal2]; norm_num⟩
  have hOwn3 : bcOwns (traceBaseBlockchain popBitEncode (actions (true, true)) 3) .rr 0 := by
    rw [traceBaseBlockchain_succ, hAct2, BaseAction.toAction_txO, stepBlockchain_txO,
      bcOwns_txOOp_iff popBitEncode 2 hTxOPre2 .rr 0]
    simp
  let notice : Bool × Bool → Option String := fun w ↦ if w.1 ∧ w.2 then some "Summons" else none
  let φ₀ : Set (Bool × Bool) := Set.univ
  let φ₂ : Set (Bool × Bool) :=
    φ₀ ∩
      {w' : Bool × Bool |
        bcOwnsBool (traceBaseBlockchain popBitEncode (actions w') 2) .cc 0 = true ∧
          bcOwnsBool (traceBaseBlockchain popBitEncode (actions w') 3) .rr 0 = true} ∩
      {w' : Bool × Bool | notice w' = some "Summons"}
  let φ₃ : Set (Bool × Bool) := {w' : Bool × Bool | w'.1 = true ∧ w'.2 = true}
  have hPC₀ : (true, true) ∈ publiclyCertified R Set.univ φ₀ :=
    mem_publiclyCertified_iff.mpr fun _ _ _ _ ↦
      mem_knows_iff.mpr fun _ _ ↦ mem_knows_iff.mpr fun _ _ ↦ trivial
  have hPC₃ : (true, true) ∈ publiclyCertified R ({.cc, .rr} : Set PopAgent) φ₃ := by
    rw [mem_publiclyCertified_iff]
    intro x hx y hy
    rw [mem_knows_iff]
    intro w₁ hw₁
    rw [mem_knows_iff]
    intro w₂ hw₂
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    all_goals
      have heq1 : ((true, true) : Bool × Bool) = w₁ := hw₁
      have heq2 : w₁ = w₂ := hw₂
      rw [← heq2, ← heq1]
      exact ⟨rfl, rfl⟩
  have hKNotice : (true, true) ∈ knows R .rr {w' | notice w' = some "Summons"} := by
    rw [mem_knows_iff]
    intro w' hw'
    have heq : ((true, true) : Bool × Bool) = w' := hw'
    rw [← heq]
    simp [notice]
  have hPrivate : ∀ w' : Bool × Bool, ((true, true), w') ∈ R .cc →
      ∀ x ∈ (Set.univ : Set PopAgent), x ≠ .cc → x ≠ .rr →
      ∃ w'' : Bool × Bool, (w', w'') ∈ R x ∧ w'' ∉ φ₃ := by
    intro w' hww' x _ hneCc hneRr
    cases x with
    | cc => exact False.elim (hneCc rfl)
    | rr => exact False.elim (hneRr rfl)
    | bystander =>
      have hEq : ((true, true) : Bool × Bool) = w' := hww'
      subst hEq
      exact ⟨(true, false), rfl, by simp [φ₃]⟩
  have hAch : AchievesAllServiceProps R Set.univ .cc .rr φ₂ φ₃ (true, true) :=
    nft_service_of_blockchain_trace (Set.mem_univ PopAgent.rr) popBitEncode_injective actions
      hPCbc hWallet 0 2 3 notice (some "Summons") hOwn2 hOwn3 hPC₀ hPC₃ hKNotice
      Set.Subset.rfl hPrivate
  have hφ₂ : (true, true) ∈ φ₂ := by
    refine ⟨⟨trivial, bcOwnsBool_eq_true_iff.mpr hOwn2, bcOwnsBool_eq_true_iff.mpr hOwn3⟩, ?_⟩
    simp [notice]
  have hBystKnows : (true, true) ∈ knows R .bystander
      {w' : Bool × Bool |
        bcOwnsBool (traceBaseBlockchain popBitEncode (actions w') 3) .rr 0 = true} := by
    rw [mem_knows_iff]
    intro w' hw'
    have hFst : true = w'.1 := hw'
    rw [Set.mem_ofPred_eq, bcOwnsBool_eq_true_iff,
      hTraceFst 3 w' (true, true) hFst.symm]
    exact hOwn3
  have hBystNotφ₃ : (true, true) ∉ knows R .bystander φ₃ := by
    intro hK
    rw [mem_knows_iff] at hK
    have hF : (true, false) ∈ φ₃ := hK (true, false) rfl
    exact Bool.false_ne_true hF.2
  exact ⟨R, hRefl, hSymm, hTrans, popBitEncode, actions, φ₀, φ₂, φ₃, popBitEncode_injective,
    trivial, hφ₂, ⟨rfl, rfl⟩, hPC₀, hAch, hBystKnows, hBystNotφ₃⟩

/-- Lemma 2 (`\label{lem.serve}`, Standard methods) and Theorem 3 (`\label{thm.sln}`, Service by
NFT), Section 5 comparison table (lines 909–930):
For every method $m \in \{\alpha, \beta, \gamma, \delta, \varepsilon\}$, there exists a multi-agent
S5 (reflexive, symmetric, transitive) epistemic Kripke model over `PopAgent` (`cc`, `rr`,
`bystander`) and 4-world space `Bool × Bool` with actual world $w_0 = (\mathrm{true},
\mathrm{true})$ satisfying `φ₀ ∧ φ₂ ∧ φ₃` (authority, valid notice delivery, and actual receipt)
and $PC(Pop, \phi_0)$ while matching the exact row of the Section 5 table (`m.MatchesTable`).
Row $\varepsilon$ is witnessed directly by `exists_nft_service_blockchain_witness`. -/
theorem exists_kripke_models_service_table (m : ServiceMethod) :
    ∃ (R : PopAgent → SetRel (Bool × Bool) (Bool × Bool))
      (_ : ∀ a, (R a).IsRefl) (_ : ∀ a, (R a).IsSymm) (_ : ∀ a, (R a).IsTrans)
      (φ₀ φ₂ φ₃ : Set (Bool × Bool)),
      (true, true) ∈ φ₀ ∧ (true, true) ∈ φ₂ ∧ (true, true) ∈ φ₃ ∧
      (true, true) ∈ publiclyCertified R Set.univ φ₀ ∧
      m.MatchesTable R φ₂ φ₃ (true, true) := by
  cases m with
  | alpha | beta =>
    let R : PopAgent → SetRel (Bool × Bool) (Bool × Bool) := fun a ↦
      match a with
      | .cc | .rr => {p | p.1 = p.2}
      | .bystander => {p | p.1.1 = p.2.1}
    have hRefl : ∀ a, (R a).IsRefl := fun a ↦ ⟨fun w ↦ by cases a <;> rfl⟩
    have hSymm : ∀ a, (R a).IsSymm := fun a ↦ ⟨fun _ _ h ↦ by cases a <;> exact h.symm⟩
    have hTrans : ∀ a, (R a).IsTrans :=
      fun a ↦ ⟨fun _ _ _ h1 h2 ↦ by cases a <;> exact h1.trans h2⟩
    let φ₀ : Set (Bool × Bool) := Set.univ
    let φ₂ : Set (Bool × Bool) := {w | w.1 = true}
    let φ₃ : Set (Bool × Bool) := {w | w.2 = true}
    refine ⟨R, hRefl, hSymm, hTrans, φ₀, φ₂, φ₃, trivial, rfl, rfl,
      mem_publiclyCertified_iff.mpr fun _ _ _ _ ↦
        mem_knows_iff.mpr fun _ _ ↦ mem_knows_iff.mpr fun _ _ ↦ trivial, ?_⟩
    refine achievesAllServiceProps_iff.mpr
      ⟨mem_servicePropA_iff.mpr (mem_knows_iff.mpr fun w hw ↦ by
          have hEq : ((true, true) : Bool × Bool) = w := hw
          rw [← hEq]; rfl),
        mem_servicePropB_iff.mpr (mem_knows_iff.mpr fun w hw ↦ by
          have hEq : ((true, true) : Bool × Bool) = w := hw
          rw [← hEq]; rfl),
        mem_servicePropC_iff.mpr (mem_knows_iff.mpr fun w hw ↦
          mem_knows_iff.mpr fun w' hw' ↦ by
            have hEq : ((true, true) : Bool × Bool) = w := hw
            have hEq' : w = w' := hw'
            rw [← hEq', ← hEq]; rfl),
        ?_⟩
    apply servicePropD_of_third_party_uncertainty
    intro w' hww' x _ hneCc hneRr
    cases x with
    | cc => exact False.elim (hneCc rfl)
    | rr => exact False.elim (hneRr rfl)
    | bystander => exact ⟨(w'.1, false), rfl, by simp [φ₃]⟩
  | gamma =>
    let R : PopAgent → SetRel (Bool × Bool) (Bool × Bool) := fun a ↦
      match a with
      | .rr => {p | p.1 = p.2}
      | .cc | .bystander => {p | p.1.1 = p.2.1}
    have hRefl : ∀ a, (R a).IsRefl := fun a ↦ ⟨fun w ↦ by cases a <;> rfl⟩
    have hSymm : ∀ a, (R a).IsSymm := fun a ↦ ⟨fun _ _ h ↦ by cases a <;> exact h.symm⟩
    have hTrans : ∀ a, (R a).IsTrans :=
      fun a ↦ ⟨fun _ _ _ h1 h2 ↦ by cases a <;> exact h1.trans h2⟩
    let φ₀ : Set (Bool × Bool) := Set.univ
    let φ₂ : Set (Bool × Bool) := {w | w.1 = true}
    let φ₃ : Set (Bool × Bool) := {w | w.2 = true}
    have hNotB : ((true, true) : Bool × Bool) ∉ ServicePropB R .cc φ₃ := by
      intro hB
      rw [mem_servicePropB_iff, mem_knows_iff] at hB
      have hFalse : (true, false) ∈ φ₃ := hB (true, false) rfl
      exact Bool.false_ne_true hFalse
    refine ⟨R, hRefl, hSymm, hTrans, φ₀, φ₂, φ₃, trivial, rfl, rfl,
      mem_publiclyCertified_iff.mpr fun _ _ _ _ ↦
        mem_knows_iff.mpr fun _ _ ↦ mem_knows_iff.mpr fun _ _ ↦ trivial, ?_⟩
    refine ⟨mem_servicePropA_iff.mpr (mem_knows_iff.mpr fun w hw ↦ by
        have hEq : ((true, true) : Bool × Bool) = w := hw
        rw [← hEq]; rfl),
      hNotB, not_servicePropC_of_not_servicePropB hNotB, ?_⟩
    apply servicePropD_of_third_party_uncertainty
    intro w' _ x _ hneCc hneRr
    cases x with
    | cc => exact False.elim (hneCc rfl)
    | rr => exact False.elim (hneRr rfl)
    | bystander => exact ⟨(w'.1, false), rfl, by simp [φ₃]⟩
  | delta =>
    -- Newspaper publication: actual world `(true, true)` satisfies `φ₀ ∧ φ₂ ∧ φ₃`, while
    -- `rr` is unaware of authority (`w.1`), `cc` is unaware of receipt (`w.2`), and `bystander`
    -- observes public receipt (`w.2`), refuting all four of (a)–(d).
    let R : PopAgent → SetRel (Bool × Bool) (Bool × Bool) := fun a ↦
      match a with
      | .rr => Set.univ
      | .cc => {p | p.1.1 = p.2.1}
      | .bystander => {p | p.1.2 = p.2.2}
    have hRefl : ∀ a, (R a).IsRefl := fun a ↦ ⟨fun w ↦ by cases a <;> trivial⟩
    have hSymm : ∀ a, (R a).IsSymm :=
      fun a ↦ ⟨fun _ _ h ↦ by cases a <;> first | trivial | exact h.symm⟩
    have hTrans : ∀ a, (R a).IsTrans :=
      fun a ↦ ⟨fun _ _ _ h1 h2 ↦ by cases a <;> first | trivial | exact h1.trans h2⟩
    let φ₀ : Set (Bool × Bool) := Set.univ
    let φ₂ : Set (Bool × Bool) := {w | w.1 = true}
    let φ₃ : Set (Bool × Bool) := {w | w.2 = true}
    have hNotA : ((true, true) : Bool × Bool) ∉ ServicePropA R .rr φ₂ := by
      intro hA
      rw [mem_servicePropA_iff, mem_knows_iff] at hA
      have hFalse : (false, true) ∈ φ₂ :=
        hA (false, true) (Set.mem_univ ((true, true), (false, true)))
      exact Bool.false_ne_true hFalse
    have hNotB : ((true, true) : Bool × Bool) ∉ ServicePropB R .cc φ₃ := by
      intro hB
      rw [mem_servicePropB_iff, mem_knows_iff] at hB
      have hFalse : (true, false) ∈ φ₃ := hB (true, false) rfl
      exact Bool.false_ne_true hFalse
    refine ⟨R, hRefl, hSymm, hTrans, φ₀, φ₂, φ₃, trivial, rfl, rfl,
      mem_publiclyCertified_iff.mpr fun _ _ _ _ ↦
        mem_knows_iff.mpr fun _ _ ↦ mem_knows_iff.mpr fun _ _ ↦ trivial, ?_⟩
    refine ⟨hNotA, hNotB, not_servicePropC_of_not_servicePropB hNotB, ?_⟩
    exact not_servicePropD_of_third_party_knows rfl (Set.mem_univ PopAgent.bystander)
      (by decide) (by decide) (mem_knows_iff.mpr fun _ hw ↦ hw.symm)
  | epsilon =>
    obtain ⟨R, hRefl, hSymm, hTrans, _, _, φ₀, φ₂, φ₃, _, h0, h2, h3, hPC0, hAch, _, _⟩ :=
      exists_nft_service_blockchain_witness
    exact ⟨R, hRefl, hSymm, hTrans, φ₀, φ₂, φ₃, h0, h2, h3, hPC0, hAch⟩

end Papers.arxiv_2310_14600
