# MATH-E3C-001: Lean/mathlib formalization

**Status: initial scaffold; NOT a formal proof of E3c.**

- Lean toolchain: v4.37.0
- mathlib: v4.37.0
- Entry point: `formalization/E3C/CharacteristicTwo.lean`
- Check: `lake update && lake exe cache get && lake env lean formalization/E3C/CharacteristicTwo.lean`

The initial file contains only elementary characteristic-two identities, useful when reducing the kernel involutions. The following are **not yet formalized**: rational-function field automorphisms, group order six, orbit-sum boundary cancellation, positive-quadrant extraction, Cartier 11-state closure, and the all-n parity theorem.

The mathematical manuscript and Python symbolic certificates remain separate evidence, not Lean proofs. Do not describe this scaffold as a completed formalization.
