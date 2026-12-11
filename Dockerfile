FROM rust:1-slim AS builder
WORKDIR /src
COPY Cargo.toml ./
COPY src ./src
RUN cargo build --release

FROM python:3-slim
ENV PYTHONUNBUFFERED=1
WORKDIR /app
COPY --from=builder /src/target/release/libgarry_drawing_guard.so /app/target/release/
COPY formal_proofs ./formal_proofs
COPY examples ./examples
CMD ["sh", "-c", "python3 examples/drawing_guard_demo.py && python3 examples/fin_settlement_swarm_demo.py && python3 examples/ind_ai_guard_demo.py"]