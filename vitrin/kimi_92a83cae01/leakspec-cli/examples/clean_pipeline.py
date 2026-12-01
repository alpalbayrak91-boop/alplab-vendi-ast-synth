"""Clean preprocessing and training pipeline (split precedes fit/fit_transform)."""

from __future__ import annotations


class StandardScalerStub:
    def fit(self, rows: list[list[float]]) -> "StandardScalerStub":
        return self

    def transform(self, rows: list[list[float]]) -> list[list[float]]:
        return rows

    def fit_transform(self, rows: list[list[float]]) -> list[list[float]]:
        self.fit(rows)
        return self.transform(rows)


class ClassifierStub:
    def fit(self, rows: list[list[float]], labels: list[int]) -> "ClassifierStub":
        return self

    def predict(self, rows: list[list[float]]) -> list[int]:
        return [0 for _ in rows]


def train_test_split(
    features: list[list[float]],
    labels: list[int],
    test_size: float = 0.25,
    shuffle: bool = False,
) -> tuple[list[list[float]], list[list[float]], list[int], list[int]]:
    _ = shuffle
    cut = max(1, int(len(features) * (1.0 - test_size)))
    return features[:cut], features[cut:], labels[:cut], labels[cut:]


def run_clean_pipeline(X: list[list[float]], y: list[int]) -> list[int]:
    X_train, X_test, y_train, y_test = train_test_split(X, y, test_size=0.25, shuffle=False)
    _ = y_test
    scaler = StandardScalerStub()
    X_train_scaled = scaler.fit_transform(X_train)
    X_test_scaled = scaler.transform(X_test)
    model = ClassifierStub()
    model.fit(X_train_scaled, y_train)
    return model.predict(X_test_scaled)
