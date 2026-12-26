"""Single entry point for the session and lemma commands."""

from . import session


def main(argv: list[str] | None = None) -> int:
    return session.main(argv, unified=True)


if __name__ == "__main__":
    raise SystemExit(main())
