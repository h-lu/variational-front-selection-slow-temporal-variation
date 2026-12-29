# Lean 4 formalization

This project formalizes the main mathematical results and important supporting statements of Haibo Lu's 37-page paper, *A variational law for front selection under slow temporal variation*. The formalization preserves the original PDE, measurable tails, variational costs, physical velocities, normalized profiles and switched Nagumo conclusions.

- **69 of 69 frozen targets locally proved:** 24 numbered results and 45 supporting propositions. Exact Challenge/Solution declaration types were checked; proof-side holes: zero.
- **Local checks:** 376 separate Lean kernel replays; Con-Ron independently accepted 57,748 declarations of the joint export. The proofs use only `propext`, `Quot.sound` and `Classical.choice`.
- The public official Palomar mechanical comparison uses 36 groups, an immutable workflow revision, and all 69 target names. The first official run is pending: no registry registration or official success is claimed.

[Theorem-to-paper map](theorem-map.tsv) · [Comparator configurations](comparators/) · [Verification workflow](../.github/workflows/lean.yml)

The canonical Challenges are separate specifications and intentionally contain placeholders for the selected theorem targets, never for definitions. Solutions are the proved implementations. Build with pinned Lean 4.36.0 and Mathlib using `lake build Solutions Checks`; compare the configurations with the independent official workflow. The sole authoritative paper edition is [the 37-page PDF](../Front-selection-illustrated.pdf). The original Lean implementation is Apache-2.0; the paper and original mathematical illustrations are CC BY 4.0. See [license scope](../LICENSE-SCOPE.md). AI-assisted development and checking used OpenAI Codex (GPT-6.3 Astra).
