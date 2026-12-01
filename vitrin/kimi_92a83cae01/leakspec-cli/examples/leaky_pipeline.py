"""Leaky preprocessing pipeline calling fit_transform on full data before train_test_split."""

from __future__ import annotations


class StandardScalerStub:
    def fit(self, rows: list[list[float]]) -> "StandardScalerStub":
        return self

    def fit_transform(self, rows: list[list[float]]) -> list[list[float]]:
        return rows


class ClassifierStub:
    def fit(self, rows: list[list[float]], labels: list[int]) -> "ClassifierStub":
        return self


def train_test_split(
    features: list[list[float]],
    labels: list[int],
    test_size: float = 0.25,
) -> tuple[list[list[float]], list[list[float]], list[int], list[int]]:
    cut = max(1, int(len(features) * (1.0 - test_size)))
    return features[:cut], features[cut:], labels[:cut], labels[cut:]


def run_leaky_pipeline(X: list[list[float]], y: list[int]) -> ClassifierStub:
    scaler = StandardScalerStub()
    X_scaled_all = scaler.fit_transform(X)
    X_train, X_test, y_train, y_test = train_test_split(X_scaled_all, y, test_size=0.25)
    _ = (X_test, y_test)
    clf = ClassifierStub()
    clf.fit(X_train, y_train)
    return clf
