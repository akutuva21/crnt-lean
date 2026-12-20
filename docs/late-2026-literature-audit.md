# Late-2026 CRNT & AI-Math Literature and Lean 4 Audit

Audit conducted on **20 December 2026** covering the late-2026 wave of AI-assisted Lean 4
formalizations and arXiv/bioRxiv chemical reaction network theory (CRNT) preprints, compared
directly against `crnt-lean` (Lean `v4.36.0`, Mathlib `v4.36.0`, MIT license).

---

## 1. Semantic, License, and Toolchain Audit of External Lean 4 Repositories

| Repository | Paper / Source | License | Lean Toolchain | Core Claim | Audit Verdict & Relation to `crnt-lean` |
|---|---|---|---|---|---|
| `openai/math` (Family 149) | *Boundedness and persistence of weakly reversible mass-action systems* (Sept 2026) & *Classwise permanence* (Oct 2026) | Apache-2.0 | `v4.34.1` | Boundedness and persistence for **all** finite weakly reversible mass-action systems (arbitrary deficiency, no complex-balance hypothesis) | **Faithful definitions** (`MassAction.lean`): `massAction` is definitionally equal (`rfl`) to `crnt-lean`'s `massActionVectorField`; `IsGlobalForwardSolution` is the genuine unclamped `[0, ∞)` ODE (`HasDerivAt`). Only minor hygiene assumptions (`0 < d`, `source ≠ target`), both harmless. Strictly stronger than complex-balanced GAC; porting 71 modules (7,900 LOC) from Apache-2.0 Lean 4.34.1 into MIT Lean 4.36.0 is a major fork. |
| `BitMiracle-AI/detailed-balance-gac` | *Global Convergence of Detailed Balanced Mass Action Systems* (2026) | Apache-2.0 | `v4.34.1` | Global convergence for all detailed-balanced mass-action systems (adapts 71 persistence modules from `openai/math` Family 149) | **Superseded inside `crnt-lean`:** commit `98f0887` (11 Oct 2026) independently closed the full complex-balanced GAC (`CRNT.Network.complexBalanced_globalAttractor`) with 0 `sorry`s and standard axioms only. |
| `sanaykshah/gac-complex-balanced` | Shah & Guo, *A machine-checked proof of the Global Attractor Conjecture for complex-balanced mass-action systems* (Nov 2026) | Apache-2.0 | `v4.34.1` | Global convergence for all complex-balanced mass-action systems (extending `detailed-balance-gac`) | **Independently closed earlier in `crnt-lean`:** `crnt-lean` closed complex-balanced GAC on 11 Oct 2026 (`98f0887`) via `CRNT/Persistence/ComplexBalancedFloor.lean` (Craciun v3 §7–§8 finite convex-geometry route), without relying on `openai/math`. |
| `hllqkb/deficiency-zero-gac` | Liu & Huang, [arXiv:2612.13307](https://arxiv.org/abs/2612.13307) (8 Dec 2026) | Apache-2.0 | `v4.34.1` | End-to-end global stability for weakly reversible deficiency-zero networks by bridging `marpaia/crnt-lean` (pinned at `7386777`, 3 Nov 2026) and `sanaykshah/gac-complex-balanced` | **Faithful bridge** (`DZGAC/Bridge.lean`): proves `weaklyReversible_toCRNT_iff`, `massActionVectorField_toCRNT` (`rfl`), `stoichSubspace_toCRNT` (`rfl`), and `isComplexBalanced_of_toCRNT`. Because `crnt-lean` already closed complex-balanced GAC internally, `CRNT/Theorems/DeficiencyZero/GlobalAttractor.lean` now proves the same end-to-end deficiency-zero global attractor theorem directly inside `crnt-lean` with no external dependency. |
| `kuhaizhongdebailanren/AIM272_lean` | Peng, Deng, Zou & Li, [arXiv:2611.36789](https://arxiv.org/abs/2611.36789) (`AIM272`), [arXiv:2612.01996](https://arxiv.org/abs/2612.01996) (`WACR`), [arXiv:2612.00935](https://arxiv.org/abs/2612.00935) (`ACRLifetime`) | **NONE** (unlicensed) | `v4.24.0` | Factorial occupation bound & finite mean return time for weakly reversible stochastic mass-action chains (AIM Problem 272); ACR under weak reverse reactions | **Cannot copy code** (no license; Lean 4.24.0). Note also that `AIM272` proves the discrete embedded jump-chain excursion bound and imports the continuous-time Norris return criterion as a classical input. We independently formalized the deterministic weak-reverse ACR theorem (`arXiv:2612.01996`, Theorem 1) in `CRNT/Examples/WeakReverseACR.lean` under MIT. |
| `zinan-huang/Ripple` | Huang et al. (2019–2026), Bournez–Graça–Pouly (2017), Soloveichik et al. (2008), Kurtz (1970/1972/1978), Ethier–Kurtz (1986) | Apache-2.0 | `v4.33.0` | CRN-computable real numbers (GPAC/PIVP), stochastic CRN Turing completeness, population-protocol majority, Kurtz mean-field & strong approximation $O(\log N / \sqrt{N})$ | **Partial overlap + complementary:** `crnt-lean` already proves process-level uniform-on-`[0, T]` Kurtz LLN (`CRNT/Stochastic/KurtzProcessLLN.lean`) and classical Chen–Doty–Soloveichik semilinearity (`CRNT/Computation/Semilinear.lean`). `Ripple` adds real-time analog CRN computability and strong approximation rates; Apache-2.0 on Lean 4.33.0 prevents drop-in vendoring without license/toolchain work. |
| `ivan-fr/crnt-multistationarity` | Besevic (Dec 2026), building on Tang & Zhang [arXiv:2608.01116](https://arxiv.org/abs/2608.01116) | **NONE** (unlicensed) | `v4.36.0` | BKK-tight 5 positive steady states (3 stable) in `(3,8,3)` and minimal 4 positive steady states in `(3,7,3)` quadratic zero-one CRNs | **Cannot copy code** (no license). We independently formalized both witness networks and their exact positive-steady-state counts directly in `crnt-lean`'s `CRNT.Network (Fin 3)` API in `CRNT/Examples/ZeroOneTristability.lean` under MIT. |
| `chanhopk/zero-one-crnt-3species` | Park (Dec 2026) | Check repo | Lean 4 | Sharp bounds, structural dichotomies, and tristability in 3-species quadratic zero-one CRNs | Complementary to `ZeroOneTristability.lean`; future target for structural exclusion certificates. |

---

## 2. Audit of the Seven Late-2026 arXiv CRNT Preprints

1. **Liu & Huang, *Global Convergence of Weakly Reversible Deficiency Zero Mass Action Systems*, [arXiv:2612.13307](https://arxiv.org/abs/2612.13307) (8 Dec 2026):**
   - Bridges `marpaia/crnt-lean` (`7386777`) and `sanaykshah/gac-complex-balanced`.
   - **Action taken:** Added `CRNT/Theorems/DeficiencyZero/GlobalAttractor.lean` proving `deficiencyZero_globalAttractor` and `deficiencyZero_trajectory_converges` directly from `crnt-lean`'s own `exists_isComplexBalanced` and `complexBalanced_globalAttractor` / `complexBalanced_trajectory_converges`, citing Horn–Jackson (1972), Feinberg (1972), Craciun (2026), and Liu–Huang (2026).

2. **Peng, Deng, Zou & Li, *Weakly reversible stochastic mass-action systems are positive recurrent*, [arXiv:2611.36789](https://arxiv.org/abs/2611.36789) (27 Nov 2026):**
   - Resolves the Anderson–Kim positive recurrence conjecture (AIM Problem 272): every finite weakly reversible stochastic mass-action CTMC is non-explosive and positive recurrent on every communicating class, with factorial stationary tails $x!\,\pi(x) \le C_\delta \exp(\delta\,m(x)\log(2+m(x)))$.
   - Proof architecture: local potentials per unbounded logarithmic direction (minimal-peak levels + layered Poisson sampling) glued by an affine approximation lemma adapted from `openai/math` Family 149 §2, yielding shell drift and excursion occupation bounds.
   - **Status in `crnt-lean`:** `CRNT/Stochastic/` currently proves positive recurrence for endotactic/tier classes (`EndotacticPositiveRecurrence.lean`, `EndotacticTierPositiveRecurrence.lean`), product-form complex-balanced networks (`ProductFormErgodic.lean`), and finite-state/Foster-Lyapunov criteria (`MinimalSemigroupErgodicInfinite.lean`). General weakly reversible stochastic positive recurrence remains a clean, high-value future formalization target (requires independent MIT formalization since `AIM272_lean` is unlicensed and on Lean 4.24.0).

3. **Peng, Deng, Zou & Li, *How far does absolute concentration robustness survive weak reverse reactions?*, [arXiv:2612.01996](https://arxiv.org/abs/2612.01996) (1 Dec 2026):**
   - Perturbs irreversible reactions of an ACR network by reverse reactions of rate $\varepsilon \mu_j$ and characterizes the range of conserved totals $T$ on which the robust species stays within relative tolerance $\delta$ of its ACR value.
   - For the minimal Shinar–Feinberg network $B \to A$, $A+B \to 2B$, proves uniqueness of the positive steady state in every class $A + B = T$ and derives the exact tolerance band $T \le T_{\max}(\varepsilon) \sim \delta \kappa_1 / (\varepsilon \mu_2)$. Also proves general $K\varepsilon^{-\gamma}$ scaling ($\gamma \in \mathbb{Q}_{>0}$) along rays and uniqueness for perturbed EnvZ–OmpR.
   - **Action taken:** Independently formalized the minimal Shinar–Feinberg weak-reverse perturbation (exact uniqueness in every positive compatibility class and exact tolerance-band characterization) in `CRNT/Examples/WeakReverseACR.lean`.

4. **Dickenstein, Pérez Millán & Shiu, *Linear relations at steady state in reaction networks*, [arXiv:2611.36463](https://arxiv.org/abs/2611.36463) (26 Nov 2026):**
   - General framework for finding affine linear relations satisfied at steady state, illustrated on two caspase-mediated apoptosis models.
   - **Relation to `crnt-lean`:** Directly complements `CRNT/Design/AffineRatioClosure.lean` and [docs/ratio-closure.md](ratio-closure.md) (which handle multiplicative/log-affine steady-state invariants and Mokhtar–Sridharan–Araujo, bioRxiv 18 Dec 2026). Future target: add the two apoptosis benchmarks and affine-linear elimination criteria.

5. **Plesa, Erban, Gasull & Craciun, *From Algebraic Curves to Chemical Limit Cycles*, [arXiv:2611.40065](https://arxiv.org/abs/2611.40065) (29 Nov 2026):**
   - Realizes real algebraic ovals (including Harnack M-curves) as hyperbolic algebraic limit cycles of planar chemical dynamical systems, including reversible realizations with quadratically many limit cycles in system degree (cubic: 2 algebraic limit cycles, 1 reversible; quartic: 4, 2 reversible).
   - **Relation to `crnt-lean`:** Directly relevant to `CRNT/Oscillation/` (which currently certifies Lotka periodic orbits and planar Poincaré–Bendixson / Hopf normal-form criteria). Algebraic invariant-curve limit cycles are far easier to certify in Lean than general Poincaré–Bendixson return maps because the limit cycle is an explicit zero locus $H(x,y)=0$ with cofactor identity $\nabla H \cdot F = K \cdot H$.

6. **Choudhary, Deshpande & Jin, *Generalized Mass-Action Rescue of Infinitesimal Homeostasis*, [arXiv:2612.16113](https://arxiv.org/abs/2612.16113) (10 Dec 2026):**
   - Studies generalized mass-action kinetics (GMAK, where kinetic complexes differ from stoichiometric complexes) on the 88 weakly reversible deficiency-zero two-species binary networks; all 63 that fail infinitesimal homeostasis under classical MAK can be rescued with kinetic deficiency zero.
   - **Relation to `crnt-lean`:** `crnt-lean` currently models classical mass-action kinetics (`CRNT/Kinetics/MassAction.lean`); supporting GMAK (`kineticSource ≠ stoichSource`) is a clean future extension.

7. **Hawi & Wechselberger, *Automated Preprocessing of Chemical Reaction Networks with CRNPreprocessor*, [arXiv:2612.15902](https://arxiv.org/abs/2612.15902) (9 Dec 2026):**
   - Combines non-dimensionalisation (`CRNNondim`, `arXiv:2611.04127`) with conservation-law reduction to remove redundant variables while preserving invariant dynamics under affine reconstruction.
   - **Relation to `crnt-lean`:** Relevant to the external Python tooling layer (`scripts/`, `Analyze.lean`) rather than core theorems.

---

## 3. Verification & Infrastructure Takeaways

- **Independent kernel replay:** Audits of `openai/math` (e.g., Andrew Sutherland's multi-kernel checks and `stubbi/qed` / `qedsquare.com`) highlight running external checkers (`leanchecker`, `lean4lean`, `comparator`) alongside Lean's own kernel and `#print axioms` guards (`test/AxiomAudit.lean`).
- **License discipline:** Keeping `crnt-lean` strictly MIT-clean requires never copying code from unlicensed repos (`AIM272_lean`, `crnt-multistationarity`) and carefully evaluating Apache-2.0 ports (`openai/math` Family 149, `Ripple`) before vendoring.
