# Sources of the three Ho modules

The Lean proof of the Prékopa–Leindler inequality is due to Jonathan Ho. The source files and their license come from revision `29768f8beeaf17295cdf3853d37da35d7e2b0a5f` of [hojonathanho/isoperimetric](https://github.com/hojonathanho/isoperimetric/tree/29768f8beeaf17295cdf3853d37da35d7e2b0a5f). The upstream project uses Lean 4.26.0-rc2. A copy of its [Apache License, Version 2.0](LICENSE-Ho-Apache-2.0.txt) is included here.

| File under `EntropyPerm/Ho/` | Material taken from the upstream project |
| --- | --- |
| `Basic.lean` | Auxiliary lemmas from `Isoperimetric/Basic.lean` |
| `PrekopaLeindler.lean` | The one-dimensional proof and the induction on dimension from `Isoperimetric/PrekopaLeindler.lean` |
| `Indicator.lean` | The specialization `prekopa_leindler_indicator` from `Isoperimetric/BrunnMinkowski.lean` |

The file headers record the project adaptations made on November 29, 2026. The declarations now live in the `EntropyPerm.Ho` namespace. The import paths and several proofs were adapted to the Lean and mathlib versions pinned in this repository.

The project supplies the adapter for the weighted inequality on finite coordinate types and its application to order polytopes. The underlying volume inequality uses Ho's prior work.
