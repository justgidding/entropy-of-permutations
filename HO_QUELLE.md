# Herkunft der drei Ho-Module

Jonathan Ho veröffentlichte den verwendeten Lean-Beweis im Projekt [hojonathanho/isoperimetric](https://github.com/hojonathanho/isoperimetric/tree/29768f8beeaf17295cdf3853d37da35d7e2b0a5f). Die Quellen und die beigefügte Lizenz stammen aus Commit `29768f8beeaf17295cdf3853d37da35d7e2b0a5f`. Das Originalprojekt verwendet Lean 4.26.0-rc2. Die vollständige Apache-Lizenz, Version 2.0, liegt daneben in [LICENSE-Ho-Apache-2.0.txt](LICENSE-Ho-Apache-2.0.txt).

| Neue Datei unter `EntropiePerm/Ho/` | Verwendeter Teil des Originals |
| --- | --- |
| `Basic.lean` | Hilfslemmata aus `Isoperimetric/Basic.lean` |
| `PrekopaLeindler.lean` | Eindimensionaler Beweis und Dimensionsinduktion aus `Isoperimetric/PrekopaLeindler.lean` |
| `Indicator.lean` | Nur die Spezialisierung `prekopa_leindler_indicator` aus `Isoperimetric/BrunnMinkowski.lean` |

Änderungen der Projektfassung vom 29. November 2026 sind in den Dateiköpfen gekennzeichnet. Die Deklarationen stehen im Namensraum `EntropiePerm.Ho`. Die Importpfade und einzelne Beweise wurden an den bereits im Entropieprojekt fixierten Lean- und mathlib-Stand angepasst. Der Adapter zur gewichteten Ungleichung für endliche Koordinatentypen und die Anwendung auf Ordnungspolytope sind eigener Projektcode. Hos allgemeiner Beweis zum Volumensatz ist vorbestehende Arbeit.
